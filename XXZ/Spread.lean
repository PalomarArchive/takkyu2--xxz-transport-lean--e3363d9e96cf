module

public import XXZ.Pinching

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

variable {L a b l r d : ℕ} {ρ : ℝ} {A U V : Op L} {T : Set ℕ}

/-- Enlarges `[l, r]` by `n` sites on each side and intersects with the block `[a, b)`. -/
def grow (a b l r n : ℕ) := Set.Ico a b ∩ Set.Icc (l-n) (r+n)

/-- One direction of the exponentially quasi-local conjugation expansion on
`[a, b)`; the zeroth term need not coincide with the input operator. -/
def Spreads (a b : ℕ) (ρ : ℝ) (U : Op L) : Prop :=
  ∀ l r : ℕ, ∀ A : Op L, Local (grow a b l r 0) A →
    ∃ f : ℕ → Op L, HasSum f (rotate U A) ∧
      ∀ n, Local (grow a b l r n) (f n) ∧ ‖f n‖ ≤ ρ^n * ‖A‖

theorem tail_le {E : Type} [NormedAddCommGroup E] {f : ℕ → E} {x : E}
    {C : ℝ} (hc : 0 ≤ C) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2) (h : HasSum f x)
    (hf : ∀ n, ‖f n‖ ≤ ρ^n * C) (d : ℕ) :
    ‖x - ∑ i ∈ range d, f i‖ ≤ 2 * ρ^d * C := by
  have hs := (hasSum_nat_add_iff' (f := f) d).mpr h
  have hg := hasSum_geometric_of_lt_one hp (show ρ < 1 by linarith)
  refine (hs.norm_le_of_bounded ((hg.mul_right (ρ^d)).mul_right C) ?_).trans ?_
  · intro i
    rw [← pow_add]
    exact hf _
  · have hh : (1-ρ)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-ρ)]
      linarith
    gcongr

/-- One-sided quasi-local approximation estimate applied separately to each
term in the reverse expansion. -/
theorem Spreads.edge (h : Spreads a b ρ U) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2)
    (ha : Local (grow a b l r 0) A) (hv : Local T V)
    (hd : ∀ n < d, Disjoint (grow a b l r n) T) :
    ‖liouv V (rotate U A)‖ ≤ 4 * ‖V‖ * ρ^d * ‖A‖ := by
  obtain ⟨f,hs,hf⟩ := h _ _ _ ha
  have hz : liouv V (∑ i ∈ range d, f i) = 0 := by
    rw [liouv_sum]
    exact sum_eq_zero fun i hi => hv.liouv_zero (hf i).1 (hd i (mem_range.mp hi)).symm
  have e := norm_comm (le_refl ‖V‖) (tail_le (norm_nonneg _) hp hp' hs (fun n => (hf n).2) d)
  rw [liouv_sub, hz, sub_zero] at e
  exact e.trans_eq (by ring)

/-- Both radius expansions are used with their original rates.
Grouping the possible first radii gives the linear prefactor. -/
theorem dephase_edge (hfwd : Spreads a b ρ U) (hrev : Spreads a b ρ Uᵀ)
    (hvU : U * Uᵀ = 1) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2)
    (ha : Local (grow a b l r 0) A) (hv : Local T V)
    (hd : ∀ n < d, Disjoint (grow a b l r n) T) :
    ‖liouv V (dephase U A)‖ ≤ 4 * ‖V‖ * (d+1:ℝ) * ρ^d * ‖A‖ := by
  obtain ⟨f,hs,hf⟩ := hfwd _ _ _ ha
  let P := fun X : Op L => liouv V (rotate Uᵀ (pinch X))
  have one (i : ℕ) (hi : i < d) : ‖P (f i)‖ ≤ 4 * ‖V‖ * ρ^d * ‖A‖ := by
    have hl : Local (grow a b (l-i) (r+i) 0) (pinch (f i)) := by
      simpa only [grow, Nat.sub_zero, add_zero] using (hf i).1.pinch
    have sep (j : ℕ) (hj : j < d-i) :
        Disjoint (grow a b (l-i) (r+i) j) T := by
      simpa only [grow, Nat.sub_sub, Nat.add_assoc] using hd (i+j) (by omega)
    refine (hrev.edge hp hp' hl hv sep).trans ?_
    calc
      _ ≤ 4 * ‖V‖ * ρ^(d-i) * (ρ^i * ‖A‖) := by
        gcongr
        exact (pinch_le _).trans (hf i).2
      _ = _ := by
        rw [← mul_assoc, mul_assoc (4 * ‖V‖), ← pow_add, Nat.sub_add_cancel hi.le]
  let R := rotate U A - ∑ i ∈ range d, f i
  have ht : ‖P R‖ ≤ 4 * ‖V‖ * ρ^d * ‖A‖ := by
    have hur : Uᵀᵀ * Uᵀ = 1 := by simpa using hvU
    exact (norm_comm le_rfl ((norm_rotate_le hur (pinch R)).trans ((pinch_le R).trans
      (tail_le (norm_nonneg _) hp hp' hs (fun n => (hf n).2) d)))).trans_eq (by ring)
  have he : liouv V (dephase U A) = P R + ∑ i ∈ range d, P (f i) := by
    simp only [P, R, dephase, pinch_sub, pinch_sum, rotate_sub, rotate_sum,
      liouv_sub, liouv_sum, sub_add_cancel]
  rw [he]
  refine (sum_le_pair ht ((norm_sum_le _ _).trans
    (sum_le_sum (fun i hi => one i (mem_range.mp hi))))).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul]
  ring

end XXZ
