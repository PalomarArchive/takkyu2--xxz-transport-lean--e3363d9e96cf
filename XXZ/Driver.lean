module

public import XXZ.Translate

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real Atom Piece

variable {m k : ℕ} {lam : ℝ}

theorem skew_project (A : Op m) : ‖project (-1) A‖ ≤ ‖A‖ := by
  rw [project]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,norm_tpose,Real.norm_eq_abs,Real.norm_eq_abs]
  norm_num
  linarith

theorem skew_project_fix {A : Op m} (h : Aᵀ = -A) : project (-1) A = A := by
  rw [project,h,smul_neg,← neg_smul,← add_smul,show (1:ℝ)/2 + -(-1/2) = 1 by norm_num,one_smul]

def pulseSaving (lam : ℝ) (k : ℕ) := exp (-10*lam*wave k)
def pulseCost (lam : ℝ) (k : ℕ) := exp (-lam)*(1/2:ℝ)^k

theorem attenuated (hl : 64 ≤ lam) (k : ℕ) :
    pulseSaving lam k * generatorBound lam k ≤ pulseCost lam k := by
  rw [pulseCost]
  apply le_trans _ (mul_le_mul_of_nonneg_left (fee_geometric hl k) (exp_pos _).le)
  rw [pulseSaving,generatorBound,gain,fee,← exp_nat_mul]
  simp only [← exp_add]
  apply exp_le_exp.mpr
  push_cast
  nlinarith [wave_pos k]

namespace Atom

variable {O : Oracle m} {u : Atom m}

def skewPiece (a : Fields m) (u : Atom m) (h : u.tile.fits m) : Piece m 0 m where
  I := u.tile.seg
  left := Nat.zero_le _
  right := h
  mat := project (-1) (op a u)
  skew := project_skew _
  loc := ((op_local _ _).smul _).add ((op_local _ _).transpose.smul _)

theorem Source.skew_mass (hu : u.Source lam k O 1 3) (hl : 0 ≤ lam)
    (a : Fields m) (i : ℕ) :
    (u.skewPiece a hu.fits).siteMass (28*lam) i ≤ pulseSaving lam k * point lam (middle k) i u := by
  have hn : ‖project (-1) (op a u)‖ ≤ u.bound :=
    (skew_project _).trans ((smul_le (hu.size.size a) (u.tile.mat_norm m)).trans_eq (mul_one _))
  by_cases h : i ∈ u.tile.seg.points
  · rw [siteMass,ite_eq_left (show i ∈ (u.skewPiece a hu.fits).I.points from h),point_here h]
    simp only [Piece.mass,skewPiece]
    refine (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans ?_
    rw [weigh,pulseSaving,← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right _ u.nonneg
    apply exp_le_exp.mpr
    have hc := hu.credit
    rw [Nat.cast_one,one_mul] at hc
    linarith only [mul_le_mul_of_nonneg_left hc hl,
      mul_nonneg (middle_pos k).le (Nat.cast_nonneg (α := ℝ) u.tile.seg.width)]
  rw [siteMass,ite_eq_right (show i ∉ (u.skewPiece a hu.fits).I.points from h),point_away h,mul_zero]

theorem pieces (hl : 0 ≤ lam) (a : Fields m) (us : List (Atom m))
    (h : ∀ u ∈ us, u.Source lam k O 1 3) :
    ∃ ps : Parts m 0 m, driver ps = project (-1) (value us a) ∧
      ∀ i, collect ps (siteMass (28*lam) i) ≤
        pulseSaving lam k * collect us (point lam (middle k) i) := by
  induction us with
  | nil => exact ⟨[],by simp [driver,project],by simp⟩
  | cons u us ih =>
    have hu := h u List.mem_cons_self
    obtain ⟨ps,hp,he⟩ := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    refine ⟨u.skewPiece a hu.fits :: ps,?_,fun i => ?_⟩
    · change project (-1) (op a u) + driver ps = _
      rw [hp,value_cons,project_add]
    rw [collect_cons,collect_cons,mul_add]
    exact add_le_add (hu.skew_mass hl a i) (he i)

end Atom

theorem Stage.pulse (S : Stage m lam k) (a : Fields m) :
    Pulse 0 m (28*lam) (pulseCost lam k) (S.skewOp a) := by
  obtain ⟨ps,hp,he⟩ := pieces S.positive a S.generator S.generator_valid
  refine ⟨ps,hp.trans (skew_project_fix (S.skew a)),fun i => ?_⟩
  exact (he i).trans ((mul_le_mul_of_nonneg_left (S.generator_mass i)
    (show 0 ≤ pulseSaving lam k from (exp_pos _).le)).trans (attenuated S.large k))

def totalCost (lam : ℝ) (k : ℕ) := ∑ i ∈ range k, pulseCost lam i

theorem totalCost_le (hl : 64 ≤ lam) (k : ℕ) : totalCost lam k ≤ 1/8 := by
  simp only [totalCost,pulseCost,← Finset.mul_sum]
  apply le_trans (mul_le_mul (exp_small hl) (geom_bound (by norm_num) (le_refl (1/2:ℝ)) k)
    (sum_nonneg fun _ _ => by positivity) (by norm_num))
  norm_num

end XXZ
