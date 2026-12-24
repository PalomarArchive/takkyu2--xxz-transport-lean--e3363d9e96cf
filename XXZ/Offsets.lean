module

public import XXZ.Charges

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

/-- Nondecreasing tuples of `q` offsets in the closed integer interval `[a, b]`. -/
def offsets (a b q : ℕ) : Finset (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → Finset (List ℕ)) (fun _ => {[]})
    (fun _ prev l => (Icc l b).biUnion fun i => (prev i).image (List.cons i)) q a

theorem offsets_zero (a b : ℕ) : offsets a b 0 = {[]} := rfl

theorem offsets_succ (a b q : ℕ) :
    offsets a b (q+1) = (Icc a b).biUnion fun i => (offsets i b q).image (List.cons i) := rfl

theorem offsets_mem {xs : List ℕ} {a b : ℕ} (h : xs.Pairwise (· ≤ ·))
    (hr : ∀ x ∈ xs, a ≤ x ∧ x ≤ b) : xs ∈ offsets a b xs.length := by
  induction xs generalizing a with
  | nil => simp [offsets_zero]
  | cons i xs ih =>
    rw [List.length_cons,offsets_succ,mem_biUnion]
    obtain ⟨he,hf⟩ := List.pairwise_cons.mp h
    refine ⟨i,mem_Icc.mpr (hr i (by simp)),mem_image.mpr ⟨xs,ih hf ?_,rfl⟩⟩
    exact fun j hj => ⟨he j hj,(hr j (by simp [hj])).2⟩

theorem offset_series (k q : ℕ) :
    ∑ i ∈ range q, exp (-tax k)^i ≤ exp (toll k) := by
  have hp := tax_pos k
  have hc := hasSum_geometric_of_lt_one (exp_pos (-tax k)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  apply (hc.summable.sum_le_tsum _ (fun _ _ => by positivity)).trans
  rw [hc.tsum_eq]
  have h₁ : exp (-tax k) ≤ (tax k+1)⁻¹ := by
    rw [exp_neg]
    exact inv_anti₀ (by positivity) (add_one_le_exp _)
  have h₂ : 0 < 1 - (tax k+1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  apply (inv_anti₀ h₂ (sub_le_sub_left h₁ 1)).trans_eq
  have h₃ : (1 - (tax k+1)⁻¹)⁻¹ = (tax k)⁻¹+1 := by
    have hh : 1-(tax k+1)⁻¹ = tax k / (tax k+1) := by field_simp; ring
    rw [hh,inv_div,add_div,div_self hp.ne',one_div,add_comm]
  rw [h₃,tax,inv_inv,sub_add_cancel]

theorem offsets_bound (k q : ℕ) {a b : ℕ} (hab : a ≤ b) :
    (#(offsets a b q):ℝ) ≤ exp (q * toll k + (b-a:ℕ)*tax k) := by
  induction q generalizing a with
  | zero =>
    rw [offsets_zero,card_singleton]
    push_cast
    have := tax_pos k
    exact one_le_exp_iff.mpr (by simp only [zero_mul,zero_add]; positivity)
  | succ q ih =>
    rw [offsets_succ]
    apply le_trans (Nat.cast_le.mpr (card_biUnion_le))
    rw [Nat.cast_sum]
    let C := exp (q*toll k + (b-a:ℕ)*tax k)
    apply le_trans (b := ∑ i ∈ Icc a b, C * exp (-tax k)^(i-a))
    · apply sum_le_sum
      intro i hi
      obtain ⟨ha,hb⟩ := mem_Icc.mp hi
      apply le_trans (Nat.cast_le.mpr card_image_le)
      apply (ih hb).trans_eq
      rw [← exp_nat_mul,show C = exp (q*toll k + (b-a:ℕ)*tax k) from rfl,← exp_add,
        Nat.cast_sub ha,Nat.cast_sub hb,Nat.cast_sub hab]
      congr 1
      ring
    rw [← Finset.mul_sum,← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_left]
    apply (mul_le_mul_of_nonneg_left (offset_series _ _) (exp_pos _).le).trans_eq
    rw [← exp_add,Nat.cast_succ]
    congr 1
    ring

theorem offset_price (k q : ℕ) {a b : ℕ} (hab : a ≤ b)
    (xs : List ℕ) (h : xs ∈ offsets a b q) :
    (Packet.pick (offsets a b q) xs h).price ≤ q*toll k + ((b-a:ℕ):ℝ)*tax k :=
  (log_le_iff_le_exp (Packet.positive (Packet.pick _ _ h))).mpr (offsets_bound k q hab)

end XXZ
