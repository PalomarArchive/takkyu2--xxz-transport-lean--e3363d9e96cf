module

public import XXZ.Contract

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L : ℕ} {C D P Q Y A S V T : Op L} {M η : ℝ}

def Stable (M : ℝ) (A : Op L) : Prop := ‖A‖ ≤ M ∧ ∃ X : Op L, A * X = 1 ∧ ‖X‖ ≤ M

def floorWeight (M : ℝ) := M⁻¹^2
def fraction (M : ℝ) := (floorWeight M)^2

theorem fraction_pos (hm : 0 < M) : 0 < fraction M := by unfold fraction floorWeight; positivity

theorem fraction_le (hm : 1 ≤ M) : fraction M ≤ 1 := by
  have hh : 0 < M := by linarith
  have e : M⁻¹ ≤ 1 := (inv_le_iff_one_le_mul₀ hh).mpr (by simpa)
  unfold fraction floorWeight
  exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (by positivity) e)

theorem Stable.lower (ha : Stable M A) (hm : 0 < M) :
    floorWeight M • (1 : Op L) ≤ gram A :=
  mat_lower ha.2.choose_spec.1 ha.2.choose_spec.2 hm

theorem Stable.upper (ha : Stable M A) :
    gram A ≤ M^2 • (1 : Op L) := by
  simpa only [gram, transpose_transpose] using mat_bound (A := Aᵀ) (M := M) (by rw [norm_tpose]; exact ha.1)

theorem Stable.split {U : Set ℕ} (ha : Stable M A) (hm : 0 < M) (hl : Local U A) :
    ∃ T : Op L, Local U T ∧ gram A = floorWeight M • (1 : Op L) + Tᵀ * T := by
  obtain ⟨R,hr,hR⟩ := ((hl.mul hl.transpose).sub (local_one.smul _)).split_psd
    (sub_nonneg.mpr (ha.lower hm))
  exact ⟨R,hr,by rw [hR,add_sub_cancel,gram]⟩

theorem Stable.scaled (ha : Stable M A) (hm : 0 < M) (S : Op L) :
    fraction M • (S * gram A * Sᵀ) ≤ floorWeight M • gram S := by
  have e := sandwich_le ha.upper S
  rw [mul_smul_comm, mul_one, smul_mul_assoc] at e
  have he := (Matrix.le_iff.mp e).smul (fraction_pos hm).le
  rw [smul_sub, smul_smul, show fraction M * M^2 = floorWeight M by
    unfold fraction floorWeight; field_simp] at he
  exact Matrix.le_iff.mpr he

theorem restored (S A : Op L) : gram (S*A) = S * gram A * Sᵀ := by
  simp [gram, transpose_mul, mul_assoc]

theorem Stable.dominate (ha : Stable M A) (hm : 0 < M) (S : Op L) :
    gram S ≤ M^2 • gram (S*A) := by
  have e := sandwich_le (ha.lower hm) S
  rw [mul_smul_comm, mul_one, smul_mul_assoc, ← restored] at e
  have he := (Matrix.le_iff.mp e).smul (sq_nonneg M)
  rw [smul_sub, smul_smul, show M^2 * floorWeight M = 1 by
    unfold floorWeight; field_simp, one_smul] at he
  exact Matrix.le_iff.mpr he

theorem mul_error (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (he : ‖A-V‖ ≤ η) (hy : ‖Y‖ ≤ 1) :
    ‖A*Y*Aᵀ - V*Y*Vᵀ‖ ≤ 2*M*η := by
  have hm := (norm_nonneg _).trans ha
  have ht := (norm_nonneg _).trans he
  rw [show A*Y*Aᵀ - V*Y*Vᵀ = (A-V)*Y*Aᵀ + V*Y*(A-V)ᵀ by
    rw [transpose_sub, sub_mul, sub_mul, mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul (norm_mul_le _ _) le_rfl (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) le_rfl (norm_nonneg _)
      (by positivity)))).trans ?_)
  rw [norm_tpose, norm_tpose]
  calc
    _ ≤ η * 1 * M + M * 1 * η := by gcongr
    _ = _ := by ring

theorem gram_error (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (he : ‖A-V‖ ≤ η) :
    ‖gram A - gram V‖ ≤ 2*M*η := by
  simpa [gram] using mul_error ha hv he (norm_one (α := Op L)).le

theorem mark_error (s : Bool) (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (he : ‖A-V‖ ≤ η)
    (hy : ‖Y‖ ≤ 1) (hc : Commute D Y) (hV : Commute Y Vᵀ) :
    |pair C D (mark s (S*A) Y) - pair C D (proxy s S (gram V) Y)| ≤
      2*M*η * massAvg C D (gram S) := by
  rw [← pair_sub]
  cases s
  · have e := pair_error C D S hc hy (gram_error ha hv he)
    rw [one_mul] at e
    simpa only [mark, Bool.false_eq_true, ite_false, proxy, restored, mul_sub, sub_mul,
      mul_assoc] using e
  · have e := pair_error' C D S (mul_error ha hv he hy)
    rw [mul_assoc V, hV.eq] at e
    simpa only [mark, ite_true, proxy, transpose_mul, gram, mul_sub, sub_mul, mul_assoc] using e

theorem mass_error (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (he : ‖A-V‖ ≤ η)
    (C D S : Op L) :
    |pair C D (gram (S*A)) - pair C D (S * gram V * Sᵀ)| ≤
      2*M*η * massAvg C D (gram S) := by
  simpa only [mark_one, proxy_one] using mark_error (C := C) (D := D) (S := S)
    true ha hv he (norm_one (α := Op L)).le (Commute.one_right _) (Commute.one_left _)

theorem cost_error (ha : ‖A‖ ≤ M) (hv : ‖V‖ ≤ M) (he : ‖A-V‖ ≤ η)
    (C D S : Op L) :
    massAvg C D (S * gram V * Sᵀ) ≤
      massAvg C D (gram (S*A)) + 2*M*η * massAvg C D (gram S) := by
  have h₁ := (abs_le.mp (mass_error ha hv he C C S)).1
  have h₂ := (abs_le.mp (mass_error ha hv he D D S)).1
  unfold massAvg at *
  linarith

theorem move_error {r z z' t e e' f f' d : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hz : z' ≤ z + d) (ht : |t| ≤ 1)
    (he : |e-e'| ≤ d) (hf : |f-f'| ≤ d)
    (h : |e'-t*f'| ≤ r*z') :
    |e-t*f| ≤ r*z + 3*d := by
  have hd := (abs_nonneg _).trans he
  have ht' : |t*(f-f')| ≤ d := by
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul ht hf (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  rw [show e-t*f = e'-t*f' + ((e-e') - t*(f-f')) by ring]
  apply (abs_add_le _ _).trans
  have hm := (abs_sub _ _).trans (add_le_add he ht')
  linarith [mul_le_mul_of_nonneg_left hz hr, mul_le_mul_of_nonneg_right hr' hd]

/-- Performs one alternating bilinear contraction step across a severed bond,
preserving both pairing signs so that non-symmetric and skew-symmetric operators
are covered. -/
theorem Blend.restore {i j k l : ℕ} {s : Bool} {τ ε : ℝ}
    (h : Blend j Q Y (!s) τ ε) (ht : |τ| ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hik : i ≤ k) (hkj : k ≤ j) (hjl : j ≤ l)
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q) (heq : Qᵀ = Q) (hn : Q ≠ 0)
    (hY : Local (Set.Ici l) Y) (hy : ‖Y‖ ≤ 1) (hM : 1 ≤ M)
    (ha : Stable M A) (hv : Stable M V) (hl : Local (Set.Iio j) V) (heV : ‖A-V‖ ≤ η) :
    Blend i (P*Q*A) Y s (mix (fraction M) τ (expected Q Y))
      ((1-fraction M)*ε + 6*M^3*η) := by
  have hm : 0 < M := by linarith
  have hf := (fraction_pos hm).le
  have hf' := fraction_le hM
  have hη := (norm_nonneg _).trans heV
  have hc := mix_abs hf hf' ht (expected_le Q hn hy)
  obtain ⟨R, hR, hr⟩ := hv.split hm hl
  intro C D hC hD
  have hY' := hY.mono (Set.Ici_subset_Ici.mpr (hkj.trans hjl))
  have hC' := hC.mono (Set.Iio_subset_Iio hik)
  have hD' := hD.mono (Set.Iio_subset_Iio hik)
  have hprox := h.shrink hp hq heq hn hY' hC' hD' hkj hR hr (hv.scaled hm (P*Q))
  have hdy : Commute D Y := hD'.commute hY' (by apply Set.disjoint_left.mpr; simp)
  have hyv : Commute Y Vᵀ := hY.commute hl.transpose
    (by apply Set.disjoint_left.mpr; simp; omega)
  have eq := mark_error (C := C) (S := P*Q) s ha.1 hv.1 heV hy hdy hyv
  have hb := move_error (mul_nonneg (sub_nonneg.mpr hf') he)
    ((mul_le_of_le_one_left he (by linarith)).trans he') (cost_error ha.1 hv.1 heV C D (P*Q)) hc
    eq (mass_error ha.1 hv.1 heV C D (P*Q)) hprox
  apply hb.trans
  have hc' := avg_mono C D (ha.dominate hm (P*Q))
  rw [avg_smul] at hc'
  rw [add_mul]
  apply add_le_add le_rfl
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc'
    (show 0 ≤ 2*M*η by positivity)) (show (0:ℝ) ≤ 3 by norm_num)).trans_eq ?_
  ring

end XXZ
