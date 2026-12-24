module

public import XXZ.DiagonalAverage

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open ProbabilityTheory

variable (A : ℕ → ℕ → ℕ → ℝ) (L : ℕ)

/-- Sums pairs at distance `d` in both orientations, counting the diagonal `d = 0` once. -/
def byDistance (A : ℕ → ℕ → ℕ → ℝ) (L d : ℕ) :=
  diagonalAvg A 0 d L + if d = 0 then 0 else diagonalAvg A d 0 L

theorem ray_sum (x : ℕ) (f : ℕ → ℝ) :
    ∑ y ∈ range L, (if x ≤ y then f y else 0) =
      ∑ d ∈ range L, if x+d < L then f (x+d) else 0 := by
  rw [← sum_filter,← sum_filter,
    show (range L).filter (fun y => x ≤ y) = Ico x L by
      ext; simp only [mem_filter,mem_range,mem_Ico]; omega,
    show (range L).filter (fun d => x+d < L) = range (L-x) by
      ext; simp only [mem_filter,mem_range]; omega, sum_Ico_eq_sum_range]

def upperTriangle (A : ℕ → ℕ → ℕ → ℝ) (L x y : ℕ) :=
  if x ≤ y then A L (x+1) (y+1) + (if y=x then 0 else A L (y+1) (x+1)) else 0

theorem triangle_sum :
    (∑ x ∈ range L, ∑ y ∈ range L, A L (x+1) (y+1)) =
      ∑ x ∈ range L, ∑ y ∈ range L, upperTriangle A L x y := by
  have he (x y : ℕ) :
      A L (x+1) (y+1) = (if x ≤ y then A L (x+1) (y+1) else 0) +
        if y < x then A L (x+1) (y+1) else 0 := by split_ifs <;> first | omega | simp
  conv_lhs =>
    enter [2,x,2,y]
    rw [he]
  simp only [sum_add_distrib]
  rw [sum_comm (f := fun x y => if y < x then A L (x+1) (y+1) else 0),
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  unfold upperTriangle
  split_ifs <;> first | rfl | omega | simp

theorem triangle_row (x : ℕ) :
    (∑ y ∈ range L, upperTriangle A L x y) =
      ∑ d ∈ range L, (diagonalTerm A 0 d L x +
        if d = 0 then 0 else diagonalTerm A d 0 L x) := by
  unfold upperTriangle
  rw [ray_sum]
  apply sum_congr rfl
  intro d _
  simp only [diagonalTerm, Nat.add_zero, max_eq_right (Nat.zero_le _), max_eq_left (Nat.zero_le _)]
  by_cases hd : d = 0
  · simp [hd]
  simp [hd]
  split <;> simp

theorem byDistance_zero (d : ℕ) (hd : L ≤ d) : byDistance A L d = 0 := by
  have he (i j : ℕ) (hm : L ≤ max i j) : diagonalAvg A i j L = 0 := by
    have hz (x : ℕ) : diagonalTerm A i j L x = 0 := by
      rw [diagonalTerm,ite_eq_right (by omega)]
    simp [diagonalAvg,avgUp,hz]
  rw [byDistance,he 0 d (by omega),he d 0 (by omega)]
  simp

theorem distance_sum :
    (∑ x ∈ range L, ∑ y ∈ range L, A L (x+1) (y+1)) / L =
      ∑' d, byDistance A L d := by
  rw [triangle_sum,tsum_eq_sum (s := range L)
    (fun d hd => byDistance_zero A L d (by simpa using hd))]
  simp only [triangle_row]
  rw [sum_comm,Finset.sum_div]
  apply sum_congr rfl
  intro d _
  rw [byDistance,diagonalAvg,diagonalAvg,avgUp,avgUp]
  by_cases e : d = 0 <;> simp [e,sum_add_distrib,add_div]

variable {W β : ℝ} (J Δ u v t : ℝ)

theorem distance_limit (hw : 0 < W) (hβ : 0 ≤ β) (d : ℕ) :
    ∃ c, ∀ h, Representative J Δ W h →
      Tendsto (fun L => byDistance (kernel J Δ h β u v t) L d) atTop (𝓝 c) := by
  obtain ⟨x,hx⟩ := diagonal_limit u v t J Δ hw hβ 0 d
  obtain ⟨y,hy⟩ := diagonal_limit u v t J Δ hw hβ d 0
  by_cases hd : d = 0
  · refine ⟨x,fun h hh => ?_⟩
    simpa only [byDistance,hd,ite_true,add_zero] using hx h hh
  · refine ⟨x+y,fun h hh => ?_⟩
    simpa only [byDistance,hd,ite_false] using (hx h hh).add (hy h hh)

theorem distance_bound {h : ℕ → ℝ} (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β) (hL : 0 < L) (d : ℕ) :
    ‖byDistance (kernel J Δ h β u v t) L d‖ ≤
      6 * pairCost J Δ W u v t * envelope (maxFactor J Δ W β) d := by
  have hx := diagonal_bound (J := J) (Δ := Δ) (i := 0) (j := d) u v t hh hβ hL
  have hy := diagonal_bound (J := J) (Δ := Δ) (i := d) (j := 0) u v t hh hβ hL
  simp only [Nat.dist_zero_left,Nat.dist_zero_right] at hx hy
  rw [Real.norm_eq_abs,byDistance]
  apply (abs_add_le _ _).trans
  split
  · rw [abs_zero]
    linarith [abs_nonneg (diagonalAvg (kernel J Δ h β u v t) 0 d L)]
  linarith

theorem mgf_common (hw : 0 < W) (hβ : 0 ≤ β) :
    ∃ c, ∀ h, Representative J Δ W h →
      Tendsto (fun L => mgf id (spectrum J Δ h β u v L) t) atTop (𝓝 c) := by
  choose f hf using distance_limit J Δ u v t hw hβ
  refine ⟨∑' d, f d,fun h hh => ?_⟩
  simp only [mgf_pairs,distance_sum]
  apply tendsto_tsum_of_dominated_convergence
    ((envelope_summable (maxFactor_one J Δ hw.le hβ)).mul_left (6*pairCost J Δ W u v t))
    (fun d => hf d h hh)
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact distance_bound L J Δ u v t hh.bounded hβ hL

end XXZ
