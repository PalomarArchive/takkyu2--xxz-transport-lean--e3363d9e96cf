module

public import XXZ.Covariance
public import XXZ.Block

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

def zone (m i : ℕ) := pad (i*m) (i*m+m)

variable {L : ℕ} {E : Config L → ℝ} {U : Op L} {β D : ℝ}

/-- Spatial variance bound with a constant independent of block width `m`
(individual sites correspond to `m = 1`). -/
def VarControl (E : Config L → ℝ) (β : ℝ) (U : Op L) (D : ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ n : ℕ, ∀ A : ℕ → Op L, (∀ i ∈ range n, Local (zone m i) (A i)) →
    variance E β U (∑ i ∈ range n, A i) ≤ D * ∑ i ∈ range n, ‖A i‖^2

def Clusters (E : Config L → ℝ) (β : ℝ) (U : Op L) (f : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ i j : ℕ, ∀ A B : Op L,
    Local (zone m i) A → Local (zone m j) B →
      |covariance E β U A B| ≤ f (Nat.dist i j) * ‖A‖ * ‖B‖

theorem dist_row {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∀ n, ∑ i ∈ range n, f i ≤ D)
    (n i : ℕ) : ∑ j ∈ range n, f (Nat.dist i j) ≤ 2*D := by
  apply le_trans (b := ∑ j ∈ range (i+n), f (Nat.dist i j))
  · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ => hf _)
  rw [sum_range_add, two_mul]
  apply add_le_add
  · apply le_trans (b := ∑ j ∈ range (i+1), f (Nat.dist i j))
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by omega)) (fun _ _ _ => hf _)
    refine le_trans (le_of_eq ?_) (hs (i+1))
    rw [← sum_range_reflect f]
    exact sum_congr rfl fun j hj => by
      rw [mem_range] at hj
      rw [Nat.dist_eq_sub_of_le_right (by omega : j ≤ i),Nat.add_sub_cancel]
  · refine le_trans (le_of_eq ?_) (hs n)
    apply sum_congr rfl
    intro j _
    rw [Nat.dist_eq_sub_of_le (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem schur_square {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i) (hs : ∀ n, ∑ i ∈ range n, f i ≤ D)
    (n : ℕ) (x : ℕ → ℝ) :
    ∑ i ∈ range n, ∑ j ∈ range n, f (Nat.dist i j) * x i * x j ≤
      2*D * ∑ i ∈ range n, x i ^ 2 := by
  have h₁ : (∑ i ∈ range n, ∑ j ∈ range n, f (Nat.dist i j) * x i ^ 2) ≤
      2*D * ∑ i ∈ range n, x i ^ 2 := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (dist_row hf hs n i) (sq_nonneg _)
  have h₂ : (∑ i ∈ range n, ∑ j ∈ range n, f (Nat.dist i j) * x j ^ 2) ≤
      2*D * ∑ i ∈ range n, x i ^ 2 := by
    rw [sum_comm]
    simpa only [Nat.dist_comm] using h₁
  have h₃ : ∀ i j, f (Nat.dist i j) * x i * x j ≤
      f (Nat.dist i j) * x i ^ 2 / 2 + f (Nat.dist i j) * x j ^ 2 / 2 := by
    intro i j
    nlinarith [mul_nonneg (hf (Nat.dist i j)) (sq_nonneg (x i-x j))]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => h₃ i j))).trans
  simp only [sum_add_distrib, ← Finset.sum_div]
  linarith

theorem Clusters.control {f : ℕ → ℝ} (h : Clusters E β U f) (hu : U * Uᵀ = 1)
    (hf : ∀ i, 0 ≤ f i) (hs : ∀ n, ∑ i ∈ range n, f i ≤ D) : VarControl E β U (2*D) := by
  intro m hm n A ha
  rw [variance_eq _ _ _ _ hu, covariance_sum]
  apply le_trans _ (schur_square hf hs n (fun i => ‖A i‖))
  exact sum_le_sum fun i hi => sum_le_sum fun j hj => (le_abs_self _).trans
    (h m hm i j (A i) (A j) (ha i hi) (ha j hj))

theorem zone_sep {m i j : ℕ} (hm : 0 < m) (hd : i+3 ≤ j) :
    Disjoint (zone m i) (zone m j) := by
  have h := Nat.mul_le_mul_right m hd
  rw [Nat.add_mul] at h
  apply Set.disjoint_left.mpr
  simp only [zone, pad, Set.mem_ofPred_eq]
  omega

theorem zone_disjoint {m i j : ℕ} (hm : 0 < m) (hd : 3 ≤ Nat.dist i j) :
    Disjoint (zone m i) (zone m j) := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h] at hd
    exact zone_sep hm (by omega)
  · rw [Nat.dist_eq_sub_of_le_right h] at hd
    exact (zone_sep hm (by omega : j+3 ≤ i)).symm

/-- Establishes uniform block-operator variance control at infinite temperature
(`β = 0`) without thermal clustering. -/
theorem zero_control (E : Config L → ℝ) (h₁ : Uᵀ * U = 1) (h₂ : U * Uᵀ = 1) :
    VarControl E 0 U 12 := by
  let f : ℕ → ℝ := fun i => if i < 3 then 2 else 0
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; split <;> norm_num
  have hc : Clusters E 0 U f := by
    intro m hm i j A B ha hb
    by_cases hd : Nat.dist i j < 3
    · simpa [f,hd] using covariance_le E 0 U A B h₁
    · rw [ha.covariance_zero hb (zone_disjoint hm (not_lt.mp hd)) E h₂]
      simp [f,hd]
  rw [show (12:ℝ) = 2 * 6 by norm_num]
  apply hc.control h₂ hf
  intro n
  have he (i : ℕ) (hi : i ∉ range 3) : f i = 0 := by
    rw [mem_range] at hi
    simp [f,hi]
  have hs : Summable f := summable_of_ne_finset_zero he
  refine (hs.sum_le_tsum (range n) (fun i _ => hf i)).trans ?_
  rw [tsum_eq_sum he]
  norm_num [f, sum_range_succ]

theorem zero_control_physical (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) :
    VarControl (energies L J Δ h) 0 (basis L J Δ h) 12 :=
  zero_control _ (basis_left J Δ h) (basis_right J Δ h)

end XXZ
