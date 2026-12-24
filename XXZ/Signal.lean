module

public import XXZ.PanelError

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a m p q : ℕ} {J Δ β W u v ω τ ε R Ω b μ x w y d Q δ : ℝ}
    {r s : ℝ} {h : ℕ → ℝ} {X Y A B : Op L}

theorem orient (hw : 0 < w) (hr : |ω-x| ≤ w/2)
    (hx : Local (Set.Ico a (a+m)) X) (hn : ‖X‖ ≤ 1) (hm : b ≤ Q)
    (hv : variance (energies L J Δ h) β (basis L J Δ h) X ≤ Q)
    (hf : Quiet (energies L J Δ h) β (basis L J Δ h) (Set.Ico a (a+m)) Q X)
    (hd : ‖defect (H L J Δ h) ω X‖ ≤ δ)
    (hs : y*Q ≤ |cov J Δ h β X (total (H L J Δ h) (density L J Δ h u v))|) :
    ∃ (Z : Op L) (θ : ℝ), Line J Δ h β u v a m x w y b δ Z θ Q 1 := by
  let θ := (ω-x)/(w/2)
  have ht : |θ| ≤ 1 := by
    unfold θ
    rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < w/2),
      div_le_iff₀ (by positivity : (0:ℝ)<w/2),one_mul]
    exact hr
  have he : x+w/2*θ = ω := by unfold θ; field_simp; ring
  let T := total (H L J Δ h) (density L J Δ h u v)
  obtain ⟨c,hc,hc'⟩ : ∃ c : ℝ, |c| = 1 ∧ c*cov J Δ h β X T = |cov J Δ h β X T| := by
    rcases le_total 0 (cov J Δ h β X T) with h₁|h₁
    · exact ⟨1,abs_one,by rw [abs_of_nonneg h₁,one_mul]⟩
    exact ⟨-1,by norm_num,by rw [abs_of_nonpos h₁,neg_one_mul]⟩
  have hcov (Y : Op L) : cov J Δ h β (c • X) Y = c*cov J Δ h β X Y := by
    simpa only [one_smul,mul_one] using
      covariance_smul (energies L J Δ h) β (basis L J Δ h) X Y c 1
  refine ⟨c • X,θ,ht,hx.smul _,?_,by rwa [mul_one],?_,?_,?_,?_⟩
  · rwa [norm_smul,Real.norm_eq_abs,hc,one_mul]
  · rw [variance_eq _ _ _ _ (basis_right _ _ _),covariance_smul,← sq,← sq_abs,hc,one_pow,one_mul,
      ← variance_eq _ _ _ _ (basis_right _ _ _)]
    exact hv
  · intro S hs' Y hy
    change |cov J Δ h β _ _| ≤ _
    rw [hcov,abs_mul,hc,one_mul]
    exact hf S hs' Y hy
  · rw [he,liouv_smul,smul_comm ω c,← smul_sub,norm_smul,Real.norm_eq_abs,hc,one_mul,mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hd _
  change _ ≤ cov J Δ h β _ T
  rw [hcov,hc']
  exact hs

def noise (R M τ ε Ω D : ℝ) (m : ℕ) :=
  ((Ω*τ + 2*ε)*(2*loss M) + 4*ε + Ω*(3*R*ε)) * (m:ℝ)^2 * D

theorem by_diff (a b : ℝ) : |a| ≤ |b| + |a-b| := by
  have h := abs_add_le b (a-b)
  rwa [show b + (a-b) = a by ring] at h

theorem signal_estimate (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 3 ≤ m)
    (hl : a+m ≤ L) (hτ : 0 ≤ τ) (ht : 4*R*ε ≤ τ^2) (hu : |r-s| ≤ Ω)
    (ha : Mode J Δ h β R μ ε r (inset a m) A)
    (hb : Mode J Δ h β R μ ε s (inset a m) B) (ho : Aᵀ*B = 0)
    (he : avg J Δ h β (Aᵀ*panel L J Δ h u v a a (a+m)*B) = d*μ) :
    |r-s| * |d*μ| ≤
      |cov J Δ h β (A*Bᵀ) (total (H L J Δ h) (density L J Δ h u v))| +
      noise R (maxFactor J Δ W β) τ ε Ω (magnitude J Δ W u v) m := by
  let Y := panel L J Δ h u v a a (a+m)
  let T := total (H L J Δ h) (density L J Δ h u v)
  let X := A*Bᵀ
  let C := (exp (-β*r)+exp (-β*s))/2
  have hC : 1 ≤ C := by unfold C; linarith only [ha.lower,hb.lower]
  have hε := (norm_nonneg _).trans ha.residual
  have hR := zero_le_one.trans (ha.lower.trans ha.upper)
  have hD := magnitude_nonneg (u := u) (v := v) J Δ ((abs_nonneg _).trans (hh 0))
  have hM := maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) hβ
  have hloss := loss_nonneg hM
  have hΩ := (abs_nonneg _).trans hu
  have h₀ : ‖Aᵀ*B‖ ≤ ε := by rw [ho,norm_zero]; exact hε
  have h₁ : Quiet (energies L J Δ h) β (basis L J Δ h) (inset a m) τ X := by
    intro S hS Z hz
    exact (transition_out ha hb hβ h₀ (hz.commute hb.loc hS.symm)).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have h₂ := panel_error hh hβ hm hl (ha.loc.mul hb.loc.transpose)
    (one_prod ha.small (one_t hb.small)) hτ h₁ (transition_defect ha hb) u v
  have h₃ := transition_test ha hb hβ h₀
    (show |avg J Δ h β (Aᵀ*Y*B) - d*μ| ≤ 0 by unfold Y; rw [he,sub_self,abs_zero])
  rw [mul_zero,add_zero] at h₃
  have h₄ : |d*μ| ≤ |cov J Δ h β X Y| + 3*R*ε*((m:ℝ)^2*magnitude J Δ W u v) := by
    apply le_trans (le_mul_of_one_le_left (abs_nonneg _) hC)
    rw [← abs_of_nonneg (zero_le_one.trans hC),← abs_mul]
    apply (by_diff (C * (d*μ)) (cov J Δ h β X Y)).trans
    rw [abs_sub_comm]
    exact add_le_add le_rfl (h₃.trans (mul_le_mul_of_nonneg_left (panel_bound J Δ hh L a m u v)
      (by positivity)))
  apply le_trans (mul_le_mul_of_nonneg_left h₄ (abs_nonneg _))
  rw [mul_add,← abs_mul]
  have h₅ := by_diff ((r-s) * cov J Δ h β X Y) (cov J Δ h β X T)
  rw [abs_sub_comm] at h₅
  refine (add_le_add (h₅.trans (add_le_add le_rfl h₂)) (mul_le_mul_of_nonneg_right hu
    (by positivity : 0 ≤ 3*R*ε*((m:ℝ)^2*magnitude J Δ W u v)))).trans ?_
  rw [add_assoc]
  apply add_le_add le_rfl
  unfold noise
  apply le_trans (b := ((Ω*τ + 2*ε)*(2*loss (maxFactor J Δ W β)) + 2*(2*ε)) *
      (m:ℝ)^2 * magnitude J Δ W u v + Ω*(3*R*ε*((m:ℝ)^2*magnitude J Δ W u v)))
  · gcongr
  exact le_of_eq (by ring)

end Band

end XXZ
