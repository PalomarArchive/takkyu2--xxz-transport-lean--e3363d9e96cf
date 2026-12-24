module

public import XXZ.Shells
public import XXZ.BulkBound

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

/-- Computes the finite-interval Gibbs expectation of an operator embedded in the ambient chain. -/
def state (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (a b : ℕ) (A : Op L) :=
  expected (halfGibbs L J Δ h β a b) A

variable {L : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ)

theorem density_matrix :
    gram (halfGibbs L J Δ h β 0 L) = basis L J Δ h *
      diagonal (fun i => Real.exp (-β * energies L J Δ h i)) * (basis L J Δ h)ᵀ := by
  let U : (Op L)ˣ := ⟨basis L J Δ h,(basis L J Δ h)ᵀ,basis_right J Δ h,basis_left J Δ h⟩
  let E := energies L J Δ h
  have e : β • (-H L J Δ h) = ↑U * diagonal ((-β) • E) * ↑U⁻¹ := by
    rw [diagonal_smul, mul_smul_comm, smul_mul_assoc, neg_smul, smul_neg]
    exact congrArg (fun X : Op L => -(β • X)) (spectral J Δ h)
  rw [gram, half_tpose, halfGibbs, ← heat_time, add_halves, segH_all, heat, e,
    Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
  simp only [Pi.smul_apply, smul_eq_mul, Real.exp_eq_exp_ℝ]
  rfl

theorem state_mean (A : Op L) :
    state L J Δ h β 0 L A = mean (energies L J Δ h) β (basis L J Δ h) A := by
  let U := basis L J Δ h
  let d := fun i => Real.exp (-β * energies L J Δ h i)
  have he : Uᵀ * U = 1 := basis_left _ _ _
  rw [state, expected, density_matrix]
  change trace (A * (U*diagonal d*Uᵀ)) / trace (U*diagonal d*Uᵀ) = _
  rw [trace_mul_cycle U, he, one_mul, trace_diagonal, ← mul_assoc A, trace_mul_cycle,
    ← mul_assoc]
  change trace (rotate U A * diagonal d) / (∑ i, d i) = _
  simp only [mean,gibbs,trace,diag_apply,mul_diagonal,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  change rotate U A i i * d i / _ = d i / _ * rotate U A i i
  rw [div_mul_eq_mul_div, mul_comm]

theorem mean_connected (X Y : Op L) :
    covariance (energies L J Δ h) β (basis L J Δ h) X Y =
      (connected false (halfGibbs L J Δ h β 0 L) X Yᵀ +
       connected false (halfGibbs L J Δ h β 0 L) Xᵀ Y)/2 := by
  let P := halfGibbs L J Δ h β 0 L
  have he (A B : Op L) :
      connected false P A B = mean (energies L J Δ h) β (basis L J Δ h) (A*B) -
      mean (energies L J Δ h) β (basis L J Δ h) A *
        mean (energies L J Δ h) β (basis L J Δ h) B := by
    rw [← state_mean, ← state_mean, ← state_mean]
    simp [connected,mark,expected,state,P,mul_assoc]
  rw [he, he, mean_tpose, mean_tpose, covariance]
  ring

theorem thermal_cov {B W : ℝ} {X Y : Op L} {i j n : ℕ}
    (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B)
    (hX : Local (Set.Iio i) X) (hY : Local (Set.Ici j) Y)
    (hij : i+reach n ≤ j) (hj : j ≤ L) (hl : 0 < L) :
    |covariance (energies L J Δ h) β (basis L J Δ h) X Y| ≤
      2 * amplitude (maxFactor J Δ W B) * ratio (maxFactor J Δ W B) ^ n * ‖X‖ * ‖Y‖ := by
  have h₁ := (thermal_chain J Δ hh hβ).decay false hX hY.transpose
    (Nat.zero_le _) hij hj hl le_rfl
  have h₂ := (thermal_chain J Δ hh hβ).decay false hX.transpose hY
    (Nat.zero_le _) hij hj hl le_rfl
  rw [norm_tpose] at h₁ h₂
  rw [mean_connected,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add h₁ h₂))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem Local.scalar_right {A : Op L} {j : ℕ} (ha : Local (Set.Ici j) A) (hj : L ≤ j) :
    ∃ c : ℝ, A = c • 1 := by
  let s₀ : Config L := fun _ => false
  refine ⟨A s₀ s₀, ?_⟩
  ext s t
  have he (i : Fin L) : i.val ∉ Set.Ici j := by rw [Set.mem_Ici]; omega
  by_cases e : s = t
  · subst t
    simpa using ha.diag_eq s s₀ (fun i hi => (he i hi).elim)
  · have hst : A s t = 0 := by
      by_contra hn
      exact e (funext fun i => ha.off s t hn i (he i))
    simp [e,hst]

theorem covariance_scalar (X : Op L) (c : ℝ) :
    covariance (energies L J Δ h) β (basis L J Δ h) X (c • 1) = 0 := by
  have ho : mean (energies L J Δ h) β (basis L J Δ h) 1 = 1 := by
    simp only [mean, rotate, mul_one, basis_left, one_apply_eq, gibbs_sum]
  simp only [covariance, transpose_smul, transpose_one, mul_smul_comm,
    mul_one, mean_smul, mean_tpose, ho]
  ring

theorem sqrt_geom_sum (q : ℝ) (n : ℕ) :
    ∑ i ∈ range (n^2), q^(Nat.sqrt i) =
      ∑ j ∈ range n, (2*(j:ℝ)+1)*q^j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← sum_range_add_sum_Ico _ (show n^2 ≤ (n+1)^2 from Nat.pow_le_pow_left (Nat.le_succ n) _), ih, sum_range_succ _ n]
    congr 1
    have he (i : ℕ) (hi : i ∈ Ico (n^2) ((n+1)^2)) : Nat.sqrt i = n := by
      rw [mem_Ico] at hi
      exact le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hi.2)) (Nat.le_sqrt'.mpr hi.1)
    rw [sum_congr rfl (fun i hi => congrArg (fun j => q^j) (he i hi)), sum_const, nsmul_eq_mul,
      Nat.card_Ico, show (n+1)^2 - n^2 = 2*n+1 by
        apply Nat.sub_eq_of_eq_add; ring]
    push_cast
    rfl

theorem sqrt_geom_summable {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    Summable (fun i : ℕ => q^(Nat.sqrt i)) := by
  have he : ‖q‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hq]
  have hs : Summable (fun j : ℕ => (2*(j:ℝ)+1)*q^j) := by
    simpa only [pow_one, add_mul, one_mul, mul_assoc] using
      ((summable_pow_mul_geometric_of_norm_lt_one 1 he).mul_left 2).add
        (summable_geometric_of_lt_one hq hq')
  apply summable_of_sum_range_le (c := ∑' j : ℕ, (2*(j:ℝ)+1)*q^j) (fun i => by positivity)
  intro n
  apply le_trans (b := ∑ i ∈ range ((n+1)^2), q^(Nat.sqrt i))
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by nlinarith))
      (fun _ _ _ => by positivity)
  rw [sqrt_geom_sum]
  exact hs.sum_le_tsum _ (fun _ _ => by positivity)

def envelope (M : ℝ) (d : ℕ) :=
  (2 * amplitude M / (ratio M)^3) * ratio M^(Nat.sqrt d)

theorem envelope_nonneg {M : ℝ} (hm : 1 ≤ M) (n : ℕ) : 0 ≤ envelope M n := by
  have h₁ := amplitude_one hm
  have h₂ := (ratio_range hm).1
  unfold envelope
  positivity

theorem envelope_summable {M : ℝ} (hm : 1 ≤ M) : Summable (envelope M) :=
  (sqrt_geom_summable (by linarith [(ratio_range hm).1]) (ratio_range hm).2).mul_left _

theorem envelope_ge {M : ℝ} (hm : 1 ≤ M) (d : ℕ) :
    2 * amplitude M * ratio M^(Nat.sqrt d - 3) ≤ envelope M d := by
  have h₁ := amplitude_one hm
  obtain ⟨hq,hq'⟩ := ratio_range hm
  have hq₀ : 0 < ratio M := by linarith
  unfold envelope
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < ratio M^3), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq₀.le hq'.le (by omega)) (by positivity)

theorem zone_gap {m i j : ℕ} (hm : 0 < m) (hij : i ≤ j)
    (hd : 3 < Nat.sqrt (Nat.dist i j)) :
    i*m + m + 1 + reach (Nat.sqrt (Nat.dist i j) - 3) ≤ j*m-1 := by
  let d := Nat.dist i j
  let n := Nat.sqrt d - 3
  have hs : n + 3 = Nat.sqrt d := by unfold n d; omega
  have e : reach n + 3 ≤ d := by
    apply le_trans _ (Nat.sqrt_le d)
    rw [← hs,reach]
    nlinarith [Nat.zero_le n]
  rw [show d = j-i from Nat.dist_eq_sub_of_le hij] at e
  have hf := Nat.mul_le_mul_right m (show i + 1 + (reach n + 2) ≤ j by omega)
  rw [Nat.add_mul, Nat.succ_mul] at hf
  change i*m + m + 1 + reach n ≤ _
  have hf' := Nat.le_mul_of_pos_right (reach n + 2) hm
  omega

theorem zone_bound {B W : ℝ} {X Y : Op L} {m i j : ℕ}
    (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B)
    (hm : 0 < m) (hij : i ≤ j) (hx : Local (zone m i) X) (hy : Local (zone m j) Y) :
    |covariance (energies L J Δ h) β (basis L J Δ h) X Y| ≤
      envelope (maxFactor J Δ W B) (Nat.dist i j) * ‖X‖ * ‖Y‖ := by
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) (hβ.1.trans hβ.2)
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (envelope_ge hM _) (norm_nonneg X)) (norm_nonneg Y))
  by_cases hd : Nat.sqrt (Nat.dist i j) ≤ 3
  · rw [Nat.sub_eq_zero_of_le hd,pow_zero,mul_one]
    apply (covariance_le _ _ _ X Y (basis_left J Δ h)).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by norm_num) (amplitude_one hM)) (norm_nonneg _)) (norm_nonneg _)
  have hg := zone_gap hm hij (not_le.mp hd)
  have hx' : Local (Set.Iio (i*m+m+1)) X := hx.mono (by intro z; simp [zone,pad])
  have hy' : Local (Set.Ici (j*m-1)) Y := hy.mono (by intro z; simp [zone,pad]; omega)
  rcases lt_or_ge (j*m-1) L with hl|hl
  · exact thermal_cov J Δ h β hh hβ hx' hy' hg hl.le (by omega)
  obtain ⟨c,rfl⟩ := hy'.scalar_right hl
  rw [covariance_scalar,abs_zero]
  have h₁ := amplitude_one hM
  have h₂ := (ratio_range hM).1
  positivity

theorem thermal_clusters {B W : ℝ} (hh : ∀ x, |h x| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B) :
    Clusters (energies L J Δ h) β (basis L J Δ h) (envelope (maxFactor J Δ W B)) := by
  intro m hm i j A C ha hc
  rcases le_total i j with he|he
  · exact zone_bound J Δ h β hh hβ hm he ha hc
  · rw [covariance_sym, Nat.dist_comm, mul_right_comm]
    exact zone_bound J Δ h β hh hβ hm he hc ha

/-- Temperature-uniform variance control derived from the bounded Hamiltonian.
No probabilistic hypothesis or diagonalization input is used. -/
theorem thermal_control {W : ℝ} (hw : 0 ≤ W) : ThermalControl J Δ W := by
  intro B hB
  have hm := maxFactor_one J Δ hw hB
  have hf := envelope_nonneg hm
  have hs := envelope_summable hm
  let Z := ∑' i : ℕ, envelope (maxFactor J Δ W B) i
  have hz : 0 ≤ Z := tsum_nonneg hf
  refine ⟨2*(Z+1),by positivity,?_⟩
  intro g hg γ hγ n
  exact (thermal_clusters J Δ g γ hg hγ).control (basis_right _ _ _) hf
    (fun k => (hs.sum_le_tsum (range k) (fun i _ => hf i)).trans (by unfold Z; linarith))

theorem upper_of_diagonalization {J Δ W : ℝ} {N : Family} (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W)
    (hg : Diagonalization J Δ W (cost J Δ W) (decay J Δ W))
    (hn : Bulk J Δ W N) : Upper J Δ W N :=
  upper_of_local hj hw hg (thermal_control J Δ (strong_parameters hj hw).2.1.le) hn

end XXZ
