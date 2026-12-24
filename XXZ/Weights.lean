module

public import XXZ.Runs
public import XXZ.Continuity

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- The price of concentrating a current is linear in the waiting time,
although the site polarization costs its square. -/
theorem load_sum (good : ℕ → Prop) (R N : ℕ) :
    ∑ n ∈ range N, cutLoad good R n ^ 2 ≤ (N:ℝ) +
    2 * (∑ n ∈ range (N+1), waitLen good R n) + ((R:ℝ)+1)^2 := by
  refine (sum_le_sum (s := range N) fun i _ => load_square good R i).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_range_sub (fun i => waitLen good R i ^ 2), sum_range_succ']
  nlinarith [wait_ge good R 0, wait_ge good R N, wait_le good R N, sq_nonneg (waitLen good R 0)]

/-- Derives eventual waiting-time, cut-load, and long-miss-run bounds from a
typical realization, choosing the cutoff `R` for each tolerance before the
chain length. -/
theorem Typical.prices {p : ℝ} {good : ℕ → Prop} (h : Typical p good)
    (hp : 0 < p) (hp' : p ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range (N+1), waitLen good R i ^ 2) ≤ 6*N/p^2 ∧
      (∑ i ∈ range N, cutLoad good R i ^ 2) ≤ 10*N/p ∧
      (∑ i ∈ range N, miss good (R+1) i) ≤ δ*N := by
  have hq := tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hp') (sub_lt_self (1:ℝ) hp)
  obtain ⟨R, hr⟩ := ((tendsto_add_atTop_iff_nat 1 |>.mpr hq).eventually_lt_const hδ).exists
  have ht := (wait_moment hp hp' R)
  have hm := (wait_limit h R).eventually_lt_const (ht.1.trans_lt
    ((div_lt_div_iff_of_pos_right hp).mpr (by norm_num : (1:ℝ) < 2)))
  have hs := (wait_sq_limit h R).eventually_lt_const (ht.2.trans_lt
    ((div_lt_div_iff_of_pos_right (by positivity : 0 < p^2)).mpr (by norm_num : (2:ℝ) < 3)))
  refine ⟨R, ?_⟩
  filter_upwards [(h (R+1)).eventually_lt_const hr, (tendsto_add_atTop_nat 1).eventually hm,
    (tendsto_add_atTop_nat 1).eventually hs, eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (((R:ℝ)+1)^2))]
    with N he hm' hs' hn hb
  have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hn0 : (0:ℝ) < N := by linarith
  simp only [avgUp, Nat.cast_add, Nat.cast_one] at he hm' hs'
  rw [div_lt_iff₀ hn0] at he
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < N+1)] at hm' hs'
  refine ⟨?_, (load_sum good R N).trans ?_, he.le⟩
  · apply hs'.le.trans
    field_simp
    linarith
  · change ((R:ℝ)+1)^2 ≤ N at hb
    have hN : (N:ℝ) ≤ N / p := by rw [le_div_iff₀ hp]; nlinarith
    have hM : 2 / p * ((N:ℝ) + 1) ≤ 4 * (N/p) := by field_simp; linarith
    rw [mul_div_assoc]
    linarith

/-- Position of the candidate cut inside block `i`, with `i * m + s` sites to
its left. -/
def center (m s i : ℕ) := i*m+s

/-- Signed forward waiting-time age profile shifted by `m - s` so that exactly
one candidate cut lies in each full block. -/
def forward (m s : ℕ) (good : ℕ → Prop) (R x : ℕ) : ℝ :=
  let t := x + (m-s)
  (t % m : ℕ) - (m:ℝ) * waitLen good R (t/m)

section Placement

variable {m s : ℕ} (good : ℕ → Prop) (R : ℕ)

theorem div_center (h : 0 < m) (hs : s ≤ m) (i : ℕ) :
    forward m s good R (center m s i) = -(m:ℝ) * waitLen good R (i+1) := by
  have he : center m s i + (m-s) = (i+1)*m := by unfold center; rw [Nat.succ_mul]; omega
  simp [forward, he, Nat.mul_div_cancel _ h]

theorem first_half (hs : 0 < s) (hs' : s ≤ m) (i j : ℕ) (hj : j < s) :
    forward m s good R (i*m+j) = (↑(j+(m-s)) : ℝ) - (m:ℝ) * waitLen good R i := by
  have hm : 0 < m := hs.trans_le hs'
  have hle : j+(m-s) < m := by omega
  have he : i*m+j+(m-s) = (j+(m-s)) + m*i := by rw [mul_comm m]; omega
  unfold forward
  simp only [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
    Nat.mod_eq_of_lt hle, Nat.div_eq_of_lt hle, zero_add]

theorem second_half (hs : s ≤ m) (i j : ℕ) (hj : s ≤ j) (hj' : j < m) :
    forward m s good R (i*m+j) = (↑(j-s) : ℝ) - (m:ℝ) * waitLen good R (i+1) := by
  have hm : 0 < m := by omega
  have hle : j-s < m := by omega
  have he : i*m+j+(m-s) = (j-s) + m*(i+1) := by rw [Nat.mul_succ,mul_comm m]; omega
  unfold forward
  simp only [he, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hm,
    Nat.mod_eq_of_lt hle, Nat.div_eq_of_lt hle, zero_add]

theorem mass_forward (hs : 0 < s) (hs' : s < m) (i j : ℕ) (hj : j < m) :
    mass (forward m s good R) (i*m+j) =
      if j+1 = s then (m:ℝ) * cutLoad good R i else 0 := by
  rw [mass, Nat.add_assoc]
  rcases lt_trichotomy (j+1) s with he | he | he
  · rw [ite_eq_right he.ne, first_half good R hs hs'.le _ _ (by omega : j < s),
      first_half good R hs hs'.le _ _ he]
    push_cast
    ring
  · rw [ite_eq_left he, first_half good R hs hs'.le _ _ (by omega : j < s),
      second_half good R hs'.le _ _ he.ge (by omega), cutLoad,
      show j+1-s = 0 by omega]
    have hcast : (j:ℝ) + ↑(m-s) + 1 = m := by exact_mod_cast (show j+(m-s)+1 = m by omega)
    push_cast
    linarith
  · rw [ite_eq_right he.ne', second_half good R hs'.le _ _ (by omega : s ≤ j) hj]
    by_cases hh : j+1 < m
    · rw [second_half good R hs'.le _ _ he.le hh,
        show j+1-s = j-s+1 by omega]
      push_cast
      ring
    · have ht : i*m + (j+1) = (i+1)*m+0 := by rw [Nat.succ_mul]; omega
      rw [ht, first_half good R hs hs'.le _ _ hs, zero_add, (show j-s+1 = m-s by omega).symm]
      push_cast
      ring

theorem load_apply {L : ℕ} (hs : 0 < s) (hs' : s < m) (N : ℕ) (B : ℕ → Op L) :
    (∑ x ∈ range (N*m), mass (forward m s good R) x • B (x+1)) =
      ∑ i ∈ range N, ((m:ℝ)*cutLoad good R i) • B (center m s i) := by
  rw [sum_rows]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single (s-1)]
  · rw [mass_forward good R hs hs' i (s-1) (by omega),
      ite_eq_left (by omega : s-1+1=s), Nat.add_assoc, Nat.sub_add_cancel hs]
    rfl
  · intro j hj he
    rw [mass_forward good R hs hs' i j (mem_range.mp hj),
      ite_eq_right (by omega : j+1 ≠ s), zero_smul]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

end Placement

theorem forward_square {m s : ℕ} (hs : 0 < s) (hs' : s < m) (good : ℕ → Prop) (R N : ℕ) :
    (∑ x ∈ range (N*m), forward m s good R x ^ 2) ≤
      2 * (m:ℝ)^3 * (∑ n ∈ range (N+1), waitLen good R n ^ 2) := by
  have hstep (i a : ℕ) (ha : a ≤ m) :
      ((a:ℝ) - m * waitLen good R i)^2 ≤ (m:ℝ)^2 * waitLen good R i ^ 2 := by
    rw [← mul_pow]
    have h0 : (a:ℝ) ≤ m * waitLen good R i :=
      (by exact_mod_cast ha : (a:ℝ) ≤ m).trans
        (le_mul_of_one_le_right (Nat.cast_nonneg _) (wait_ge good R _))
    rw [sub_sq]
    nlinarith [(show (0:ℝ) ≤ a from Nat.cast_nonneg _)]
  rw [sum_rows]
  calc
    _ ≤ ∑ i ∈ range N, (m:ℝ)^3 * (waitLen good R i^2 + waitLen good R (i+1)^2) := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _ ∈ range m, (m:ℝ)^2 * (waitLen good R i^2 + waitLen good R (i+1)^2) := by
          apply sum_le_sum
          intro j hj
          by_cases h : j < s
          · rw [first_half good R hs hs'.le i j h, mul_add]
            exact (hstep _ _ (by omega)).trans (le_add_of_nonneg_right (by positivity))
          · rw [second_half good R hs'.le i j (by omega) (mem_range.mp hj), mul_add]
            exact (hstep (i+1) _ ((Nat.sub_le _ _).trans (mem_range.mp hj).le)).trans
              (le_add_of_nonneg_left (by positivity))
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      rw [← Finset.mul_sum, sum_add_distrib, mul_assoc, mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [two_mul]
      apply add_le_add
      · rw [sum_range_succ]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · rw [sum_range_succ']
        exact le_add_of_nonneg_right (sq_nonneg _)

/-- Bounds the finite-box residual current variance over `N` complete blocks:
only failed runs of length `R + 1` leave an uncorrected order-one current. -/
theorem residual_cost {G : ℕ → Prop} {R N : ℕ} {C ε : ℝ}
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (f : ℕ → ℝ)
    (hg : ∀ i ∈ range N, G i → f i ≤ ε)
    (hb : ∀ i ∈ range N, ¬G i → f i ≤ C) :
    (∑ i ∈ range N, cutLoad G R i ^ 2 * f i) ≤
      ε * (∑ i ∈ range N, cutLoad G R i ^ 2) + C * (∑ i ∈ range N, miss G (R+1) i) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [mul_comm ε, mul_comm C]
  by_cases h : G i
  · exact (mul_le_mul_of_nonneg_left (hg i hi h) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (miss_ge _ _ _) hC))
  · rw [load_fail G R i h, miss_sq]
    exact (mul_le_mul_of_nonneg_left (hb i hi h) (miss_ge _ _ _)).trans
      (le_add_of_nonneg_left (mul_nonneg (miss_ge _ _ _) hε))

end XXZ
