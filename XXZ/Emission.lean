module

public import XXZ.Sew

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


open scoped MatrixOrder
variable {L p q a b m : ℕ} {J Δ W β ε r s : ℝ} {h f g : ℕ → ℝ} {P : Op L}

def seed (p q : ℕ) (P : Op L) := Pᵀ * vac L (collar p q) * P

theorem seed_floor (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ)
    (hs : collar p q ⊆ Set.Ico a b) (he : P * vac L (Set.Ico a b) = vac L (Set.Ico a b))
    (ht : Pᵀ = P) :
    avg J Δ h β (vac L (Set.Ico a b)) ≤ avg J Δ h β (seed p q P) := by
  have hp : (vac L (collar p q) * P)ᵀ * vac L (Set.Ico a b) = vac L (Set.Ico a b) := by
    rw [transpose_mul,vac_tpose,mul_assoc,vac_mul hs,ht,he]
  have hv := contains_vac hp
  rw [transpose_mul,vac_tpose,← mul_assoc,mul_assoc Pᵀ,vac_sq] at hv
  exact avg_mono J Δ h β hv

theorem create_dot (hl : q ≤ L) (hf : OnStrip p q f) (g : ℕ → ℝ) (P : Op L) :
    (create p q f P)ᵀ * create p q g P = innerSum p q f g • seed p q P := by
  rw [create,create,transpose_mul,← mul_assoc,mul_assoc Pᵀ,packet_dot strip_in hl hf,
    mul_smul_comm,smul_mul_assoc,seed]

theorem create_orthogonal (hp : 0 < p) (hq : p < q) (hl : q ≤ L)
    (hf : Wave J Δ h p q r f) (hg : Wave J Δ h p q s g) (hne : r ≠ s) (P : Op L) :
    (create p q f P)ᵀ * create p q g P = 0 := by
  rw [create_dot hl hf.zero,Wave.orthogonal hp hq hf hg hne,zero_smul]

theorem create_panel (u v c : ℝ) (ha : a < p) (hb : q < b) (hq : p < q) (hl : q < L)
    (hf : Wave J Δ h p q r f) (hg : Wave J Δ h p q s g) (hne : r ≠ s)
    (β : ℝ) (P : Op L) :
    avg J Δ h β ((create p q f P)ᵀ * panel L J Δ h u v c a b * create p q g P) =
      mix u v r s * moment p q c f g * avg J Δ h β (seed p q P) := by
  rw [create,create,transpose_mul,← mul_assoc,mul_assoc Pᵀ,
    mul_assoc Pᵀ,packet_panel u v c ha hb hq hl hf hg hne,mul_smul_comm,smul_mul_assoc]
  exact mean_smul _ _ _ _ _

def fee (W β : ℝ) := 1 + exp (β*W) + 2*β*(1+exp (β*W))

theorem fee_one (W : ℝ) (hβ : 0 ≤ β) : 1 ≤ fee W β := by
  unfold fee
  have := exp_pos (β*W)
  exact (le_add_of_nonneg_right this.le).trans (le_add_of_nonneg_right (by positivity))

theorem innerSum_le_one (hn : ∑ i ∈ Ico p q, |f i| ≤ 1) :
    innerSum p q f f ≤ 1 := by
  apply le_trans _ hn
  apply sum_le_sum
  intro i hi
  have h₁ := (single_le_sum (f := fun k => |f k|) (fun k _ => abs_nonneg _) hi).trans hn
  nlinarith [sq_abs (f i),mul_le_of_le_one_left (abs_nonneg (f i)) h₁]

structure Beam (J Δ W : ℝ) (h : ℕ → ℝ) (p q : ℕ) (ε r : ℝ) (f : ℕ → ℝ) : Prop extends
    Wave J Δ h p q r f where
  level : -W ≤ r ∧ r ≤ 0
  small : ∑ i ∈ Ico p q, |f i| ≤ 1
  left : |f p| ≤ ε
  right : |f (q-1)| ≤ ε

theorem beam_mode (hβ : 0 ≤ β) (hp : 2 ≤ p) (hq : p < q) (hl : q+2 ≤ L)
    (hs : collar p q ⊆ Set.Ico a b)
    (hx : Prepared J Δ h a b (p-2) (q+2) ε P)
    (hf : Beam J Δ W h p q ε r f) :
    Mode J Δ h β (fee W β) (avg J Δ h β (seed p q P)) (28*coupling J Δ*ε) r
      (Set.Ico a b) (create p q f P) := by
  have he := create_cost hp hq hl hx hf.toWave hf.small hf.left hf.right
  have hε := (norm_nonneg _).trans he
  have hr : exp (-β*r) ≤ exp (β*W) := exp_le_exp.mpr (by
    linarith only [mul_le_mul_of_nonneg_left hf.level.1 hβ])
  have hr' := exp_pos (β*W)
  refine ⟨((packet_local strip_in).mono hs).mul hx.loc,
    one_prod (packet_norm hf.small) hx.small,he,?_,one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hf.level.2),?_,?_⟩
  · have ht : 0 ≤ avg J Δ h β (seed p q P) := by
      have hv := (self_psd (vac L (collar p q) * P))
      rw [transpose_mul,vac_tpose,← mul_assoc,mul_assoc Pᵀ,vac_sq] at hv
      simpa [avg,mean,rotate,seed] using avg_mono J Δ h β hv
    rw [create_dot (by omega : q ≤ L) hf.zero,avg,mean_smul]
    exact (mul_le_of_le_one_left ht (innerSum_le_one hf.small)).trans
      (le_add_of_nonneg_right hε)
  · unfold fee
    exact (hr.trans (le_add_of_nonneg_left zero_le_one)).trans
      (le_add_of_nonneg_right (by positivity))
  unfold fee
  exact (mul_le_mul_of_nonneg_left (add_le_add_right hr _) (by positivity : 0 ≤ 2*β)).trans
    (le_add_of_nonneg_left (by positivity))

end Band

end XXZ
