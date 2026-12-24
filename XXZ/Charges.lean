module

public import XXZ.Packets

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

/-- Prefix-code weight allocated per child when encoding offset positions. -/
def toll (k : ℕ) := 61/25 + wave k / 35
def tax (k : ℕ) := (exp (toll k) - 1)⁻¹

theorem toll_pos (k : ℕ) : 0 < toll k := by unfold toll; linarith [wave_one k]
theorem tax_pos (k : ℕ) : 0 < tax k :=
  inv_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (toll_pos k)))

theorem wave_mono : Monotone wave :=
  monotone_nat_of_le_succ fun k => by rw [wave_step]; linarith [wave_one k]

theorem tax_drop {k : ℕ} (hk : 22 ≤ k) : tax (k+1) ≤ tax k * (1/2) := by
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr (toll_pos k))
  have h₂ := sub_pos.mpr (one_lt_exp_iff.mpr (toll_pos (k+1)))
  have h₃ : exp (toll k) * 2 ≤ exp (toll (k+1)) := by
    conv_lhs => rhs; rw [← exp_log (by norm_num : (0:ℝ)<2)]
    rw [← exp_add,exp_le_exp,toll,toll,wave_step]
    have hw : 130 ≤ wave 22 := by norm_num [wave]
    linarith [hw.trans (wave_mono hk),log_two_lt_d9]
  rw [tax,tax,one_div,← mul_inv]
  exact inv_anti₀ (by positivity) (by linarith)

theorem tax_bound (k : ℕ) (x y : ℝ) (hx : 0 ≤ x) (ht : x ≤ toll k) (hy : 0 ≤ y)
    (he : 1 ≤ y * ((∑ i ∈ range 10, x^i / i.factorial)-1)) : tax k ≤ y := by
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (toll_pos k))
  rw [tax,inv_le_iff_one_le_mul₀ hp]
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
    ((sum_le_exp_of_nonneg hx 10).trans (exp_le_exp.mpr ht)) _) hy)

section Initial
theorem tax_0 : tax 0 ≤ 94/1000 := by
  apply tax_bound 0 (246/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_1 : tax 1 ≤ 93/1000 := by
  apply tax_bound 1 (247/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_2 : tax 2 ≤ 92/1000 := by
  apply tax_bound 2 (248/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_3 : tax 3 ≤ 91/1000 := by
  apply tax_bound 3 (249/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_4 : tax 4 ≤ 90/1000 := by
  apply tax_bound 4 (250/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_5 : tax 5 ≤ 88/1000 := by
  apply tax_bound 5 (252/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_6 : tax 6 ≤ 86/1000 := by
  apply tax_bound 6 (254/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_7 : tax 7 ≤ 83/1000 := by
  apply tax_bound 7 (257/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_8 : tax 8 ≤ 80/1000 := by
  apply tax_bound 8 (261/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_9 : tax 9 ≤ 77/1000 := by
  apply tax_bound 9 (265/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_10 : tax 10 ≤ 73/1000 := by
  apply tax_bound 10 (270/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_11 : tax 11 ≤ 67/1000 := by
  apply tax_bound 11 (277/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_12 : tax 12 ≤ 62/1000 := by
  apply tax_bound 12 (285/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_13 : tax 13 ≤ 56/1000 := by
  apply tax_bound 13 (295/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_14 : tax 14 ≤ 49/1000 := by
  apply tax_bound 14 (308/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_15 : tax 15 ≤ 41/1000 := by
  apply tax_bound 15 (325/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_16 : tax 16 ≤ 33/1000 := by
  apply tax_bound 16 (345/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_17 : tax 17 ≤ 26/1000 := by
  apply tax_bound 17 (370/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_18 : tax 18 ≤ 19/1000 := by
  apply tax_bound 18 (402/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_19 : tax 19 ≤ 13/1000 := by
  apply tax_bound 19 (442/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_20 : tax 20 ≤ 8/1000 := by
  apply tax_bound 20 (491/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_21 : tax 21 ≤ 5/1000 := by
  apply tax_bound 21 (553/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_22 : tax 22 ≤ 3/1000 := by
  apply tax_bound 22 (631/100) <;> norm_num [toll,wave,Finset.sum_range_succ,Nat.factorial]

theorem tax_front : (∑ i ∈ range 22, tax i) ≤ 1326/1000 := by
  have he := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (tax_0) tax_1) tax_2) tax_3) tax_4) tax_5) tax_6) tax_7) tax_8) tax_9) tax_10) tax_11) tax_12) tax_13) tax_14) tax_15) tax_16) tax_17) tax_18) tax_19) tax_20) tax_21
  simp only [sum_range_succ,sum_range_zero,zero_add]
  exact he.trans_eq (by norm_num)

end Initial

theorem tax_tail (n : ℕ) : tax (22+n) ≤ 3/1000 * (1/2)^n := by
  induction n with
  | zero => simpa using tax_22
  | succ n ih =>
    rw [← Nat.add_assoc,pow_succ,← mul_assoc]
    exact (tax_drop (by omega)).trans (mul_le_mul_of_nonneg_right ih (by norm_num))

theorem tax_total (k : ℕ) : ∑ i ∈ range k, tax i ≤ 4/3 := by
  have hu : ∑ i ∈ range k, tax (22+i) ≤ 3/1000 * 2 := by
    apply (sum_le_sum (fun i _ => tax_tail i)).trans
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h := hg.summable.sum_le_tsum (range k) (fun _ _ => by positivity)
    rw [hg.tsum_eq] at h
    exact h.trans_eq (by norm_num)
  have hm : range k ⊆ range (22+k) := range_mono (by omega)
  apply (sum_le_sum_of_subset_of_nonneg hm (fun i _ _ => (tax_pos i).le)).trans
  rw [sum_range_add]
  linarith [tax_front]

theorem unary_bits (k : ℕ) : (k:ℝ)+2 ≤ (64/25)*wave k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 | 1 | 2 => norm_num [wave]
    | k+3 =>
      have he := ih (k+2) (by omega)
      rw [show k+3=k+2+1 by omega,wave_step]
      push_cast at he ⊢
      linarith [Nat.cast_nonneg (α := ℝ) k]

end XXZ
