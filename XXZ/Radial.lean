module

public import XXZ.Vectors
public import XXZ.Dipole

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


def halfRow (j i : ℕ) := (1/2:ℝ) ^ Nat.dist i j

theorem half_sum {s : Finset ℕ} {q : ℕ} (hs : s ⊆ range q) (j : ℕ) :
    ∑ i ∈ s, halfRow j i ≤ 4 := by
  have hg (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i ≤ 2 := by
    have he : (∑ i ∈ range n, (1/2:ℝ)^i) + 2*(1/2:ℝ)^n = 2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ,pow_succ]; linarith only [ih]
    linarith only [he,show 0 ≤ (1/2:ℝ)^n by positivity]
  have hd := dist_row (f := fun k => (1/2:ℝ)^k) (fun _ => by positivity) hg q j
  apply le_trans (b := ∑ i ∈ range q, halfRow j i)
  · exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold halfRow; positivity)
  simp only [halfRow, Nat.dist_comm _ j]
  exact hd.trans_eq (by norm_num)

def Wells.midpt (F : Wells) := ((F.l:ℝ) + F.r)/2

theorem Wells.sep_pos (F : Wells) : 0 < (F.sep:ℝ) :=
  Nat.cast_pos.mpr (Nat.sub_pos_of_lt F.order)

theorem Wells.sep_one (F : Wells) : 1 ≤ (F.sep:ℝ) := by
  exact_mod_cast (Nat.sub_pos_of_lt F.order : 1 ≤ F.sep)

theorem Wells.dist_weight {F : Wells} {j : ℕ} (hj : F.well j) (i : ℕ) :
    |posWeight F.midpt i| ≤ (F.sep:ℝ)*(Nat.dist i j+1:ℝ) := by
  have he : |(j:ℝ)-i| = Nat.dist i j := by
    rcases le_total i j with hi|hi
    · rw [Nat.dist_eq_sub_of_le hi,Nat.cast_sub hi,abs_of_nonneg]
      exact sub_nonneg.mpr (by exact_mod_cast hi)
    rw [Nat.dist_eq_sub_of_le_right hi,Nat.cast_sub hi,abs_sub_comm,abs_of_nonneg]
    exact sub_nonneg.mpr (by exact_mod_cast hi)
  have hw : |F.midpt-j| ≤ (F.sep:ℝ) := by
    rw [abs_le,midpt,sep,Nat.cast_sub F.order.le]
    have hl : (F.l:ℝ) < F.r := by exact_mod_cast F.order
    rcases hj with rfl|rfl <;> constructor <;> linarith only [hl]
  apply (abs_sub_le F.midpt (j:ℝ) i).trans
  rw [he]
  linarith only [hw,le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (Nat.dist i j)) F.sep_one]

theorem weighted_power (n : ℕ) (hn : 0 < n) :
    (n+1:ℝ) * (1/1000:ℝ)^n ≤ (1/250:ℝ)*(1/2:ℝ)^n := by
  have ht : (n+1:ℝ) ≤ 2^n := by exact_mod_cast (Nat.lt_two_pow_self : n+1 ≤ 2^n)
  apply (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (1/1000:ℝ)^n)).trans
  rw [← mul_pow,show (2:ℝ)*(1/1000) = 1/250*(1/2) by norm_num,mul_pow]
  exact mul_le_mul_of_nonneg_right (by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/250)
      (by norm_num) (show 1 ≤ n from hn)) (by positivity)

theorem Wells.tail_weight {F : Wells} {i j : ℕ} (hj : F.well j) (hi : i ≠ j) :
    |posWeight F.midpt i| * (1/1000:ℝ)^Nat.dist i j ≤ (F.sep:ℝ)/250 * halfRow j i := by
  apply (mul_le_mul_of_nonneg_right (Wells.dist_weight hj i)
    (by positivity : 0 ≤ (1/1000:ℝ)^Nat.dist i j)).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (weighted_power _ (by simp [Nat.dist]; omega))
    F.sep_pos.le).trans_eq (by unfold halfRow; ring)

theorem power_cross {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/100000000)
    (d m n : ℕ) (hd : 8 ≤ d) (hm : d ≤ m+n) :
    t^m * t^n ≤ t*(1/2:ℝ)^d/768 * (1/1000:ℝ)^m := by
  let b : ℝ := 1/1000
  have hb : 0 ≤ b := by unfold b; norm_num
  have hb' : b ≤ 1/2 := by unfold b; norm_num
  have h₁ : b^(d-2) ≤ (1/2:ℝ)^d / 768 := by
    have h₀ := pow_le_pow_left₀ hb hb' (d-8)
    calc
      _ = b^6*b^(d-8) := by rw [← pow_add]; congr 1; omega
      _ ≤ b^6*(1/2:ℝ)^(d-8) := by gcongr
      _ = b^6 * 256 * (1/2:ℝ)^d := by
        conv_rhs => rw [show d = 8+(d-8) by omega,pow_add]
        ring
      _ ≤ _ := by
        rw [div_eq_mul_one_div _ 768,mul_comm ((1/2:ℝ)^d)]
        exact mul_le_mul_of_nonneg_right (by unfold b; norm_num) (by positivity)
  calc
    _ = t*t^(m+n-1) := by
      rw [← pow_add,← pow_succ',show m+n-1+1=m+n by omega]
    _ ≤ t*(b^2)^(m+n-1) := by
      gcongr
      unfold b
      linarith only [ht']
    _ = t*b^(2*(m+n-1)) := by rw [pow_mul]
    _ ≤ t*b^(m+(d-2)) := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hb (by unfold b; norm_num) (by omega)) ht.le
    _ = t*(b^m*b^(d-2)) := by rw [pow_add]
    _ ≤ t*(b^m*((1/2:ℝ)^d/768)) := by gcongr
    _ = _ := by unfold b; ring

end Band

end XXZ
