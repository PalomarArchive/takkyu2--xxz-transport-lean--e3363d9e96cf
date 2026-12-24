module

public import XXZ.Driver
public import XXZ.Sampling

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Matrix.Norms.L2Operator

variable {m k : ℕ} {J Δ lam ε : ℝ}

def boxH (J Δ : ℝ) (x : Fields m) := H m J Δ (fromWord x)

theorem boxH_sym (J Δ : ℝ) (x : Fields m) : (boxH J Δ x)ᵀ = boxH J Δ x := by
  simpa only [boxH,IsHermitian,conjTranspose_eq_transpose_of_trivial] using H_hermitian m J Δ (fromWord x)

namespace Stage

variable (S : Stage m lam k)

def Approximates (J Δ ε : ℝ) (S : Stage m lam k) :=
  ∀ x : Fields m, Passes S.oracle lam k x →
    (S.residual x)ᵀ = S.residual x ∧ ∃ U : Op m,
      Travel 0 m (28*lam) (totalCost lam k) U ∧ Commute U (mag m) ∧
      ‖rotate U (boxH J Δ x) - S.matrix x‖ ≤ ε

theorem advance (he : 0 < ε) (ha : S.Approximates J Δ (ε/2)) :
    ∃ N, (S.step N).Approximates J Δ ε := by
  obtain ⟨N,hN⟩ := S.precise (half_pos he)
  refine ⟨N,fun x hx => ?_⟩
  obtain ⟨hv,U,hu,hm,hb⟩ := ha x (S.passes_prior hx)
  let K := S.skewOp x
  have hk := S.pulse x
  have ht : totalCost lam (k+1) = totalCost lam k + pulseCost lam k := sum_range_succ _ _
  have hg : Commute (heat (-K) 1) (mag m) := ((S.magnetic x).neg_left.smul_left _).exp_left
  refine ⟨S.step_sym hv N hx,U*heat (-K) 1,ht.symm ▸ hu.step hk,hm.mul_left hg,?_⟩
  rw [rotate_seq]
  apply (norm_triangle _ (rotate (heat (-K) 1) (S.matrix x)) _).trans
  have h₁ : ‖rotate (heat (-K) 1) (rotate U (boxH J Δ x)) -
      rotate (heat (-K) 1) (S.matrix x)‖ ≤ ε/2 := by
    rw [← rotate_sub]
    exact (norm_rotate_le (heat_orth hk.skew _) _).trans hb
  have h₂ : ‖rotate (heat (-K) 1) (S.matrix x) - (S.step N).matrix x‖ ≤ ε/2 := by
    rw [heat_rotate hk.skew,evolve,heat,heat,one_smul,one_smul]
    exact hN x hv hx
  exact (add_le_add h₁ h₂).trans_eq (add_halves _)

end Stage

theorem finite_stages (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam))
    (k : ℕ) (he : 0 < ε) : ∃ S : Stage m lam k, S.Approximates J Δ ε := by
  induction k generalizing ε with
  | zero =>
    let S := Initial.stage hm hl hc
    refine ⟨S,fun x _ => ?_⟩
    have hh : S.matrix x = boxH J Δ x :=
      Initial.matrix hm hl hc x (fromWord x) (fun i => by simp [fromWord,i.isLt])
    have ht : totalCost lam 0 = 0 := by simp [totalCost]
    refine ⟨S.residual_sym (by rw [hh,boxH_sym]),1,?_,Commute.one_left _,?_⟩
    · rw [ht]; exact .nil
    rw [hh,rotate_one,sub_self,norm_zero]
    exact he.le
  | succ k ih =>
    obtain ⟨S,hS⟩ := ih (half_pos he)
    obtain ⟨N,hN⟩ := S.advance he hS
    exact ⟨_,hN⟩

theorem almost_diagonal (hm : 0 < m) (hl : 64 ≤ lam) (hc : coupling J Δ ≤ exp (-64*lam))
    (he : 0 < ε) :
    ∃ O : Oracle m, ∀ x ∈ O.good lam, ∃ U : Op m, ∃ C : ℝ, Travel 0 m (28*lam) C U ∧
      C ≤ 1/8 ∧ Commute U (mag m) ∧ ∃ d : Config m → ℝ,
      ‖rotate U (boxH J Δ x) - diagonal d‖ ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (m*exp (-lam))
  rw [zero_mul] at ht
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (half_pos he))).exists
  obtain ⟨S,hS⟩ := finite_stages hm hl hc k (half_pos he)
  refine ⟨S.oracle,fun x hx => ?_⟩
  obtain ⟨_,U,hu,hmag,hb⟩ := hS x (fun _ _ hfit hh => hh.sane hx hfit)
  refine ⟨U,_,hu,totalCost_le hl _,hmag,Atom.energy S.ds x,?_⟩
  apply (norm_triangle _ (S.matrix x) _).trans
  apply (add_le_add hb _).trans_eq (add_halves ε)
  rw [← S.diagonal_eq,Stage.matrix,add_sub_cancel_left]
  exact (S.residual_bound x).trans hk.le

end XXZ
