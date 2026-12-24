module

public import XXZ.Sever

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L : ℕ} {S X Y A V : Op L} {M : ℝ} {a b k i j n : ℕ}

theorem expected_bound (hs : S ≠ 0) (X : Op L) : |expected S X| ≤ ‖X‖ := by
  have hh := pair_error (1:Op L) 1 S (Commute.one_left X) le_rfl (norm_one (α := Op L)).le
  simp only [massAvg,pair,transpose_one,one_mul,mul_one,add_div,add_halves,mul_assoc] at hh
  rw [expected, abs_div,abs_of_pos (gram_trace_pos hs),div_le_iff₀ (gram_trace_pos hs)]
  exact hh

theorem connected_trivial (hs : S ≠ 0) (X Y : Op L) :
    |connected true S X Y| ≤ 2 * ‖X‖ * ‖Y‖ := by
  have hh := pair_error (1:Op L) 1 S (Commute.one_left X) le_rfl (le_refl ‖Y‖)
  simp only [massAvg,pair,transpose_one,one_mul,add_div,add_halves,mul_assoc] at hh
  have ht : |trace (X * mark true S Y) / trace (gram S)| ≤ ‖X‖ * ‖Y‖ := by
    rw [abs_div,abs_of_pos (gram_trace_pos hs),div_le_iff₀ (gram_trace_pos hs)]
    simpa only [mark,ite_true,mul_assoc,gram] using hh
  unfold connected
  apply (abs_sub _ _).trans
  rw [abs_mul]
  refine (add_le_add ht (mul_le_mul (expected_bound hs X) (expected_bound hs Y)
    (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem connected_sub (S X Y A : Op L) :
    connected true S (X-A) Y = connected true S X Y - connected true S A Y := by
  simp only [connected,expected,sub_mul,trace_sub,sub_div]
  ring

theorem connected_change (hs : Sᵀ = S) (hn : S ≠ 0) (ha : S*A ≠ 0) (Y : Op L) :
    expected (S*A) Y - expected S Y =
      trace (gram S) / trace (gram (S*A)) * connected true S (gram A) Y := by
  have e : trace (gram A * gram S) = trace (gram (S*A)) := by
    rw [restored,trace_mul_cycle,hs]
    rw [trace_mul_comm (gram A), show gram S = S*S by rw [gram, hs]]
  have e' : trace (gram A * mark true S Y) = trace (Y * gram (S*A)) := by
    rw [restored,hs]
    change trace (gram A * (S*Y*Sᵀ)) = trace (Y*(S*gram A*S))
    rw [hs, ← mul_assoc, ← mul_assoc (gram A), mul_assoc (gram A*S),trace_mul_comm (gram A*S)]
    simp only [mul_assoc]
  have h₁ := (gram_trace_pos hn).ne'
  have h₂ := (gram_trace_pos ha).ne'
  unfold connected expected
  rw [e,e']
  field_simp

theorem change_bound (hm : 1 ≤ M) (hs : Sᵀ = S) (hn : S ≠ 0)
    (hA : Stable M A) (hv : Stable M V) (hS : S*A ≠ 0)
    (hV : ‖A-V‖ ≤ M * (1/2)^n)
    (h : |connected true S (gram V) Y| ≤
      2*amplitude M * ratio M ^ n * ‖gram V‖ * ‖Y‖) :
    |expected (S*A) Y - expected S Y| ≤
      ((4+2*amplitude M)*M^4) * ratio M ^ n * ‖Y‖ := by
  have hm' : 0 < M := by linarith
  have hr := (ratio_range hm).1
  have hr' : 0 < ratio M := by linarith
  have ham := amplitude_one hm
  have hr₀ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hr n
  have hz : trace (gram S) / trace (gram (S*A)) ≤ M^2 := by
    rw [div_le_iff₀ (gram_trace_pos hS)]
    simpa only [trace_smul,smul_eq_mul] using trace_le (hA.dominate hm' S)
  have he := gram_error hA.1 hv.1 hV
  have ht := connected_trivial hn (gram A - gram V) Y
  rw [connected_sub] at ht
  have hu : ‖gram V‖ ≤ M^2 := by
    rw [sq]; exact (norm_mul_le V Vᵀ).trans
      (mul_le_mul hv.1 (by rw [norm_tpose]; exact hv.1) (norm_nonneg _) hm'.le)
  rw [connected_change hs hn hS,abs_mul,abs_of_pos (div_pos (gram_trace_pos hn) (gram_trace_pos hS))]
  have he' : |connected true S (gram A) Y| ≤
      2 * (2*M*(M*ratio M^n)) * ‖Y‖ + 2*amplitude M*ratio M^n * M^2 * ‖Y‖ := by
    have ht' := (abs_sub_le (connected true S (gram A) Y) (connected true S (gram V) Y) 0)
    rw [sub_zero,sub_zero] at ht'
    apply ht'.trans
    apply add_le_add (ht.trans ?_) (h.trans ?_)
    · have hh : ‖gram A - gram V‖ ≤ 2*M*(M*ratio M^n) := he.trans (by gcongr)
      gcongr
    · gcongr
  refine (mul_le_mul hz he' (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

def buffer (n : ℕ) := reach n + (n+1)
def impact (M : ℝ) := (4+2*amplitude M)*M^4

theorem impact_nonneg (hm : 1 ≤ M) : 0 ≤ impact M := by
  have := amplitude_one hm
  unfold impact
  positivity

theorem buffer_pos (n : ℕ) : 0 < buffer n := by unfold buffer; omega

variable {H : ℕ → ℕ → Op L}

theorem Chain.remove_edge (hh : Chain H M) (hi : InvertibleChain H)
    (ha : a < k) (hb : k < b) (hl : b ≤ L)
    (hY : (∃ i, Local (Set.Iio i) Y ∧ a ≤ i ∧ i + buffer n ≤ k) ∨
      ∃ j, Local (Set.Ici j) Y ∧ k + buffer n ≤ j ∧ j ≤ b) :
    |expected (H a b) Y - expected (sever H k a b) Y| ≤
      impact M * ratio M ^ n * ‖Y‖ := by
  let H' := sever H k
  have hc := hh.severed hi k
  have hn := hc.ne a b (ha.trans hb) hl
  have he := hc.symm a b (ha.trans hb) hl
  obtain ⟨A,V,heq,hA,hV,hv,hd⟩ := hh.edge a k b ha hb hl n
  have he' : H a b = H' a b * A := by simpa only [H',sever,ite_eq_left (show a < k ∧ k < b from ⟨ha,hb⟩)] using heq
  rw [he']
  refine change_bound hh.large he hn hA hV (by rw [← he']; exact hh.ne _ _ (ha.trans hb) hl) hd ?_
  have gv : Local (Set.Ico (k-(n+1)) (k+(n+1))) (gram V) := hv.mul hv.transpose
  rcases hY with ⟨i,hY,hai,hik⟩|⟨j,hY,hkj,hjb⟩
  · unfold buffer at hik
    rw [connected_flip he, mul_right_comm]
    exact hc.decay true hY (gv.mono Set.Ico_subset_Ici_self) hai (by omega) (by omega)
      (ha.trans hb) hl
  · unfold buffer at hkj
    exact hc.decay true (gv.mono Set.Ico_subset_Iio_self) hY (by omega) (by omega) hjb
      (ha.trans hb) hl

/-- Replaces the full-chain thermal expectation with a two-sided open-box expectation,
including windows touching either endpoint. -/
theorem Chain.window (hh : Chain H M) (hi : InvertibleChain H)
    (hia : i ≤ a) (hab : a < b) (hbj : b ≤ j) (hl : j ≤ L)
    (hY : Local (Set.Ico (a+buffer n) (b-buffer n)) Y) :
    |expected (H i j) Y - expected (H a b) Y| ≤ 2*impact M * ratio M ^ n * ‖Y‖ := by
  have hpos := impact_nonneg hh.large
  have hrat := (ratio_range hh.large).1
  have hrat' : 0 ≤ ratio M := by linarith
  by_cases e : b < a + 2*buffer n
  · obtain ⟨c,rfl⟩ := (hY.mono (T := Set.Ici L)
      (by intro z; simp only [Set.mem_Ico,Set.mem_Ici]; omega)).scalar_right le_rfl
    have he (S : Op L) (hs : S ≠ 0) : expected S (c • 1) = c := by
      rw [expected_smul]
      simp only [expected,one_mul,div_self (gram_trace_pos hs).ne',mul_one]
    rw [he _ (hh.ne _ _ (hia.trans_lt (hab.trans_le hbj)) hl),
      he _ (hh.ne _ _ hab (hbj.trans hl)),sub_self,abs_zero]
    positivity
  have he₁ : |expected (H i j) Y - expected (H a j) Y| ≤ impact M * ratio M ^ n * ‖Y‖ := by
    rcases hia.eq_or_lt with eq|lt
    · subst i; rw [sub_self,abs_zero]; positivity
    have hj : a < j := by omega
    have hy := hY.mono Set.Ico_subset_Ici_self
    rw [← hh.right_expected hi lt hj hl (hy.mono (Set.Ici_subset_Ici.mpr (by omega)))]
    exact hh.remove_edge hi lt hj hl (.inr ⟨_,hy,le_rfl,by omega⟩)
  have he₂ : |expected (H a j) Y - expected (H a b) Y| ≤ impact M * ratio M ^ n * ‖Y‖ := by
    rcases hbj.eq_or_lt with eq|lt
    · subst j; rw [sub_self,abs_zero]; positivity
    have hy := hY.mono Set.Ico_subset_Iio_self
    rw [← hh.left_expected hi hab lt hl (hy.mono (Set.Iio_subset_Iio (by omega)))]
    exact hh.remove_edge hi hab lt hl (.inl ⟨_,hy,by omega,by omega⟩)
  exact (abs_sub_le _ _ _).trans ((add_le_add he₁ he₂).trans_eq (by ring))

theorem state_window {J Δ W B β : ℝ} {h : ℕ → ℝ}
    (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B) (hab : a < b) (hb : b ≤ L)
    (hy : Local (Set.Ico (a+buffer n) (b-buffer n)) Y) :
    |mean (energies L J Δ h) β (basis L J Δ h) Y - state L J Δ h β a b Y| ≤
      2*impact (maxFactor J Δ W B) * ratio (maxFactor J Δ W B)^n * ‖Y‖ := by
  rw [← state_mean]
  exact (thermal_chain J Δ hh hβ).window (half_invertible J Δ h β) (Nat.zero_le _) hab hb le_rfl hy

end XXZ
