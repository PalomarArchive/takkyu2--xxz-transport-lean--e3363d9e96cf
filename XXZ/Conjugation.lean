module

public import XXZ.Update

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open NormedSpace

section General

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R]

/-- Real endomorphisms of the space of operators, acting on the left and the right. -/
def mulL (A : R) : R →L[ℝ] R := ContinuousLinearMap.mul ℝ R A
def mulR (A : R) : R →L[ℝ] R := (ContinuousLinearMap.mul ℝ R).flip A

theorem mulL_apply (A B : R) : mulL A B = A*B := rfl
theorem mulR_apply (A B : R) : mulR A B = B*A := rfl

theorem powers_L (A B : R) (n : ℕ) : (mulL A ^ n) B = A^n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mulL_apply,pow_succ',mul_assoc]

theorem powers_R (A B : R) (n : ℕ) : (mulR A ^ n) B = B*A^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,mulR_apply,pow_succ,mul_assoc]

variable [CompleteSpace R]

theorem exp_map_apply (T : R →L[ℝ] R) (B : R) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • (T^n) B) (exp T B) := by
  have h := (expSeries_hasSum_exp (𝕂 := ℝ) T).mapL (ContinuousLinearMap.apply ℝ R B)
  simp only [expSeries_apply_eq,ContinuousLinearMap.apply_apply,smul_apply] at h
  exact h

theorem exp_L (A B : R) : exp (mulL A) B = exp A * B := by
  apply HasSum.unique (exp_map_apply _ _)
  simpa only [powers_L,expSeries_apply_eq,smul_mul_assoc] using
    (expSeries_hasSum_exp (𝕂 := ℝ) A).mul_right B

theorem exp_R (A B : R) : exp (mulR A) B = B * exp A := by
  apply HasSum.unique (exp_map_apply _ _)
  simpa only [powers_R,expSeries_apply_eq,mul_smul_comm] using
    (expSeries_hasSum_exp (𝕂 := ℝ) A).mul_left B

omit [CompleteSpace R] in
theorem comm_l_r (A B : R) : Commute (mulL A) (mulR B) := by
  show mulL A * mulR B = mulR B * mulL A
  apply ContinuousLinearMap.ext
  intro X
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mulL_apply,
    mulR_apply,mulR_apply,mulL_apply,mul_assoc]

omit [CompleteSpace R] in
theorem powers_ad (A B : R) (n : ℕ) :
    ((mulL A + mulR (-A)) ^ n) B = (fun X => A*X-X*A)^[n] B := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,add_apply,
      mulL_apply,mulR_apply,mul_neg,Function.iterate_succ_apply',sub_eq_add_neg]

theorem series_ad_generic (A B : R) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • (fun X => A*X-X*A)^[n] B) (exp A * B * exp (-A)) := by
  have h := exp_map_apply (mulL A + mulR (-A)) B
  have he := NormedSpace.exp_add_of_commute_of_mem_ball (comm_l_r A (-A))
    ((expSeries_radius_eq_top ℝ (R →L[ℝ] R)).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ (R →L[ℝ] R)).symm ▸ edist_lt_top _ _)
  simp only [powers_ad,he,mul_apply_eq_comp,
    exp_L,exp_R,← mul_assoc] at h
  exact h

end General

theorem series_ad {m : ℕ} (A B : Op m) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ • commPower A n B) (exp A * B * exp (-A)) :=
  series_ad_generic A B

variable {m k : ℕ} {lam : ℝ}

theorem commPower_affine (A B C : Op m) (c : ℝ) (n : ℕ) :
    commPower A n (B + c • C) = commPower A n B + c • commPower A n C := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [commPower_succ,ih,liouv_add,liouv_smul,commPower_succ,commPower_succ]

theorem commTerm_split {A D F : Op m} (V : Op m) (hc : liouv A D = -F) (n : ℕ) :
    commTerm A V F n = (n.factorial:ℝ)⁻¹ • commPower A n V +
      ((n+1).factorial:ℝ)⁻¹ • commPower A (n+1) D := by
  have he : commPower A (n+1) D = commPower A n (liouv A D) :=
    Function.iterate_succ_apply _ _ _
  rw [commTerm,neg_smul,← smul_neg,← hc,commPower_affine,he,smul_add,
    smul_smul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,_root_.mul_inv_rev]

theorem commTerm_sum {A D F : Op m} (V : Op m) (hc : liouv A D = -F) :
    HasSum (commTerm A V F) (exp A * (D+V) * exp (-A) - D) := by
  have h := (series_ad A V).add ((hasSum_nat_add_iff' 1).mpr (series_ad A D))
  have h₀ : commPower A 0 D = D := rfl
  simp only [sum_range_one,Nat.factorial_zero,Nat.cast_one,inv_one,one_smul,h₀] at h
  convert h using 1
  · funext n
    exact commTerm_split _ hc n
  rw [mul_add,add_mul]
  abel

theorem Stage.tail_sum (S : Stage m lam k) {a : Fields m}
    (hv : (S.residual a)ᵀ = S.residual a) (N : ℕ) :
    HasSum (fun n => commTerm (S.skewOp a) (S.residual a) (S.fastOp a) (n+N+1))
      (exp (S.skewOp a) * S.matrix a * exp (-S.skewOp a) -
        (S.diagonalOp a + Atom.value (S.proposals N) a)) := by
  have h := (hasSum_nat_add_iff' 1).mpr (commTerm_sum (S.residual a) (S.cancel a))
  have h₀ : commTerm (S.skewOp a) (S.residual a) (S.fastOp a) 0 = S.slowOp a := by
    simp only [commTerm,Nat.factorial_zero,Nat.cast_zero,zero_add,Nat.cast_one,inv_one,
      commPower,Function.iterate_zero_apply,neg_one_smul,one_smul]
    rw [← S.split a hv,add_neg_cancel_right]
  rw [sum_range_one,h₀] at h
  rw [S.proposals_value,matrix]
  convert (hasSum_nat_add_iff' N).mpr h using 1
  abel

end XXZ
