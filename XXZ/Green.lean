module

public import XXZ.Dirichlet

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {t e e' : ℝ} {V : ℕ → ℝ} {i j : ℕ}
variable (hm : Medium F t V) (he : e ∈ windowE) (hj : F.well j)

def source (j i : ℕ) : ℝ := if i = j then 1 else 0

theorem Wells.source_vanish (hj : F.well j) (i : ℕ) (hi : F.q ≤ i) : source j i = 0 := by
  have := (mem_Ico.mp (Wells.well_mem hj)).2
  simp [source,show i ≠ j by omega]

open Classical in
def green (F : Wells) (t : ℝ) (V : ℕ → ℝ) (j : ℕ) (e : ℝ) :=
  if h : ∃ u : ℕ → ℝ, ∀ i, rowAt F t V e u i = source j i then Classical.choose h
  else (0 : ℕ → ℝ)

theorem free_ne (hi : F.free i) (hj : F.well j) : i ≠ j := by
  rintro rfl
  exact Wells.well_fixed hj hi

include hm he hj

theorem Medium.green_row (i : ℕ) : rowAt F t V e (green F t V j e) i = source j i := by
  have hs := hm.solvable he (source j) (Wells.source_vanish hj)
  rw [green,dite_eq_left hs]
  exact Classical.choose_spec hs i

theorem Medium.green_free (hi : F.free i) :
    (V i-e)*green F t V j e i = t*(green F t V j e (i-1)+green F t V j e (i+1)) := by
  have hh := hm.green_row he hj i
  rw [rowAt,ite_eq_left hi,source,ite_eq_right (free_ne hi hj)] at hh
  exact sub_eq_zero.mp hh

theorem Medium.green_fixed (hi : ¬F.free i) :
    green F t V j e i = if i = j then 1 else 0 := by
  simpa only [rowAt,ite_eq_right hi,source] using hm.green_row he hj i

theorem Medium.green_one : green F t V j e j = 1 := by
  rw [hm.green_fixed he hj (Wells.well_fixed hj),ite_eq_left rfl]

theorem Medium.green_zero : OnStrip F.p F.q (green F t V j e) := by
  intro i hi
  have hn : ¬F.free i := fun h => hi (mem_Ico.mpr ⟨h.1,h.2.1⟩)
  rw [hm.green_fixed he hj hn,ite_eq_right (show i ≠ j by
    rintro rfl; exact hi (Wells.well_mem hj))]

theorem Medium.green_pos (i : ℕ) : 0 ≤ green F t V j e i := by
  apply hm.compare he (u := fun _ => 0) _ i
  intro k
  rw [hm.green_row he hj]
  simp only [rowAt,source]
  split_ifs <;> norm_num

omit hm he hj in
theorem radial (t : ℝ) (hi : 0 < i) (hne : i ≠ j) :
    t*(t^Nat.dist (i-1) j + t^Nat.dist (i+1) j) =
      (1+t^2)*t^Nat.dist i j := by
  rcases lt_or_gt_of_ne hne with h|h
  · rw [show Nat.dist (i-1) j = Nat.dist (i+1) j + 2 by simp [Nat.dist]; omega,
      show Nat.dist i j = Nat.dist (i+1) j + 1 by simp [Nat.dist]; omega,pow_add,pow_succ]
    ring
  rw [show Nat.dist (i+1) j = Nat.dist (i-1) j + 2 by simp [Nat.dist]; omega,
    show Nat.dist i j = Nat.dist (i-1) j + 1 by simp [Nat.dist]; omega,pow_add,pow_succ]
  ring

theorem Medium.green_upper (i : ℕ) : green F t V j e i ≤ t^Nat.dist i j := by
  apply hm.compare he (v := fun k => t^Nat.dist k j) _ i
  intro k
  rw [hm.green_row he hj,rowAt,source]
  have ht := hm.pos
  split_ifs with h h' h''
  · subst k
    exact False.elim (Wells.well_fixed hj h')
  · simp [h]
  · rw [radial t (F.first.trans_le h''.1) h]
    apply sub_nonneg.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith only [(hm.bounds he h'').1,hm.tiny,ht]
  exact pow_nonneg ht.le _

theorem Medium.green_one_le (i : ℕ) : green F t V j e i ≤ 1 :=
  (hm.green_upper he hj i).trans (pow_le_one₀ hm.pos.le (by linarith only [hm.tiny]))

theorem Medium.green_perturb (he' : e' ∈ windowE) (i : ℕ) :
    green F t V j e i ≤ green F t V j e' i + 2*|e-e'| := by
  apply hm.compare he (v := fun k => green F t V j e' k + 2*|e-e'|) _ i
  intro k
  rw [hm.green_row he hj,rowAt]
  by_cases hk : F.free k
  · rw [ite_eq_left hk,source,ite_eq_right (free_ne hk hj)]
    have hd := abs_nonneg (e-e')
    have h₁ := mul_le_mul (le_abs_self (e-e')) (hm.green_one_le he' hj k)
      (hm.green_pos he' hj k) hd
    have h₂ : 1 ≤ 2*((V k-e)-2*t) := by linarith only [(hm.bounds he hk).1,hm.tiny]
    linarith only [hm.green_free he' hj hk,h₁,mul_le_mul_of_nonneg_right h₂ hd]
  rw [ite_eq_right hk,hm.green_fixed he' hj hk,source]
  exact le_add_of_nonneg_right (by positivity)

theorem Medium.green_lipschitz (he' : e' ∈ windowE) (i : ℕ) :
    |green F t V j e i - green F t V j e' i| ≤ 2*|e-e'| := by
  have hn := hm.green_perturb he' hj he i
  rw [abs_sub_comm e' e] at hn
  rw [abs_le]
  constructor <;> linarith only [hn, hm.green_perturb he hj he' i]

end Band

end XXZ
