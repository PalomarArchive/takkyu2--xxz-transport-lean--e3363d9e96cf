module

public import XXZ.IterationMass

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real Atom
open scoped Classical

variable {m k : ℕ} {lam : ℝ}

theorem collect_partition {α E : Type*} [AddCommMonoid E] (xs : List α)
    (p : α → Prop) (f : α → E) :
    collect (xs.filter fun x => decide (p x)) f +
    collect (xs.filter fun x => decide (¬ p x)) f = collect xs f := by
  rw [collect_filter,collect_filter,← collect_add]
  apply collect_congr
  intro u _
  by_cases h : p u <;> simp [h]

theorem saved_weight (k : ℕ) :
    exp (reserve (k+1) - reserve k) + 2 * exp (-20*wave k) ≤ 1 := by
  have hw := wave_pos k
  have hd : 0 < 1+wave k := by positivity
  have h₁ : exp (reserve (k+1) - reserve k) ≤ wave k/(1+wave k) := by
    rw [reserve_next,reserve,show 4/wave k-5/wave k = -(1/wave k) by ring,exp_neg,
      inv_le_iff_one_le_mul₀ (exp_pos _),div_mul_eq_mul_div,le_div_iff₀ hd]
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (1/wave k)) hw.le
    field_simp at he
    linarith
  have h₂ : 2*exp (-20*wave k) ≤ 1/(1+wave k) := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) hd]
    linarith [add_one_le_exp (20*wave k),wave_one k]
  apply (add_le_add h₁ h₂).trans
  rw [← add_div,div_le_iff₀ hd]
  linarith

namespace Stage

variable (S : Stage m lam k)

def gained (N : ℕ) := (S.retained N).filter fun u => decide u.tile.diagonal
def carried (N : ℕ) := (S.retained N).filter fun u => decide (¬u.tile.diagonal)

theorem mem_gained {N : ℕ} {u : Atom m} :
    u ∈ S.gained N ↔ u ∈ S.retained N ∧ u.tile.diagonal := by simp [gained]

theorem mem_carried {N : ℕ} {u : Atom m} :
    u ∈ S.carried N ↔ u ∈ S.retained N ∧ ¬u.tile.diagonal := by simp [carried]

theorem mem_next {N : ℕ} {u : Atom m} :
    u ∈ (S.ds++S.gained N)++S.carried N ↔ u ∈ S.ds ∨ u ∈ S.retained N := by
  rw [List.mem_append,List.mem_append,S.mem_gained,S.mem_carried]
  tauto

theorem budget (N : ℕ) :
    Small lam (reserve (k+1)) (exp (-lam)) ((S.ds++S.gained N)++S.carried N) := by
  have he := (S.stock.left.small.drop ((next_le_middle k).trans (middle_le_reserve k))).append
    ((S.proposal_mass N).filter fun u => decide u.toStamp.Sane)
  have hh : Small lam (reserve (k+1)) (exp (-lam)) (S.ds++S.retained N) := by
    apply he.mono
    rw [margin,← mul_assoc 2,← add_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (saved_weight k)
  intro i
  rw [collect_append,collect_append,add_assoc,gained,carried,
    collect_partition (S.retained N) (fun u => u.tile.diagonal),← collect_append]
  exact hh i

theorem next_stock (N : ℕ) :
    Stock lam (k+1) ((S.ds++S.gained N)++S.carried N) := by
  refine ⟨fun u hu => ?_,S.budget N⟩
  rcases S.mem_next.mp hu with hd|hr
  · have h := S.stock.left.valid _ hd
    exact ⟨h.toGood,h.rank.trans (Nat.le_succ _),h.sane⟩
  exact (S.retained_valid N _ hr).1

/-- Propagates the weighted operator bound, all resonance tests, and term
histories to stage `k + 1` with an arbitrary truncation degree `N`. -/
def step (N : ℕ) : Stage m lam (k+1) where
  oracle := S.updated
  ds := S.ds++S.gained N
  vs := S.carried N
  large := S.large
  stock := S.next_stock N
  history := by
    intro u hu
    rcases S.mem_next.mp hu with hd|hr
    · exact S.past_history _ (List.mem_append_left _ hd)
    exact (S.retained_valid N _ hr).2.2
  diag := fun u hu => (List.mem_append.mp hu).elim (S.diag u) fun h => (S.mem_gained.mp h).2
  off := fun _ hu => (S.mem_carried.mp hu).2
  current := fun _ hu => (S.retained_valid N _ (S.mem_carried.mp hu).1).2.1

theorem step_matrix {a : Fields m} (N : ℕ) (h : Passes (S.step N).oracle lam (k+1) a) :
    (S.step N).matrix a = S.diagonalOp a + value (S.proposals N) a := by
  rw [← S.retained_value h N]
  change fieldOp a + value (S.ds++S.gained N) a + value (S.carried N) a =
    fieldOp a + value S.ds a + value (S.retained N) a
  rw [value_append,add_assoc,add_assoc,add_assoc]
  congr 2
  exact collect_partition (S.retained N) (fun u => u.tile.diagonal) (op a)

theorem residual_sym {a : Fields m} (h : (S.matrix a)ᵀ = S.matrix a) :
    (S.residual a)ᵀ = S.residual a := by
  rw [matrix,transpose_add,S.diagonal_sym] at h
  exact add_left_cancel h

theorem step_sym {a : Fields m} (hv : (S.residual a)ᵀ = S.residual a)
    (N : ℕ) (h : Passes (S.step N).oracle lam (k+1) a) :
    ((S.step N).residual a)ᵀ = (S.step N).residual a := by
  apply (S.step N).residual_sym
  rw [S.step_matrix N h,transpose_add,S.diagonal_sym,S.proposal_sym hv]

end Stage

end XXZ
