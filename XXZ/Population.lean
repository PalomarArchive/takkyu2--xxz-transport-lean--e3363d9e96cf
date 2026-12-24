module

public import XXZ.GroundCost

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


open scoped MatrixOrder
variable {L a b k m l r : ℕ} {Y A P : Op L} {M W J Δ β : ℝ} {h : ℕ → ℝ}
  {S : ℕ → ℕ → Op L} {T : Set ℕ}

theorem restored_mass (hm : 0 < M) (hs : Stable M A) (hp : P ≠ 0) (ha : P*A ≠ 0)
    (Y : Op L) :
    fraction M * expected P (Yᵀ*Y) ≤ expected (P*A) (Yᵀ*Y) := by
  have h₁ : floorWeight M * pair Y Y (gram P) ≤ pair Y Y (gram (P*A)) := by
    have he := sandwich_le (hs.lower hm) P
    rw [mul_smul_comm,mul_one,smul_mul_assoc,← restored] at he
    simpa only [pair_smul,gram] using pair_mono Y he
  have h₂ : fraction M * trace (gram (P*A)) ≤ floorWeight M * trace (gram P) := by
    have he := hs.scaled hm P
    rw [← restored] at he
    simpa only [trace_smul,smul_eq_mul] using trace_le he
  have hy := pair_nonneg Y (gram_psd P)
  rw [expected,expected,← mul_div_assoc,div_le_div_iff₀ (gram_trace_pos hp) (gram_trace_pos ha)]
  change fraction M * pair Y Y (gram P) * _ ≤ pair Y Y (gram (P*A)) * _
  linarith only [mul_le_mul_of_nonneg_left h₂ hy,mul_le_mul_of_nonneg_right h₁
    (gram_trace_pos hp).le]

theorem cut_mass (hs : Chain S M) (hi : InvertibleChain S)
    (ha : a < k) (hb : k < b) (hl : b ≤ L) (T : Set ℕ) :
    fraction M * expected (sever S k a b) (vac L T) ≤ expected (S a b) (vac L T) := by
  obtain ⟨A,_,he,hA,_⟩ := hs.edge a k b ha hb hl 0
  have hn := (hs.severed hi k).ne a b (ha.trans hb) hl
  have hp := hs.ne a b (ha.trans hb) hl
  rw [sever,ite_eq_left ⟨ha,hb⟩] at hn ⊢
  rw [he] at hp ⊢
  simpa only [vac_tpose,vac_sq] using
    restored_mass (zero_lt_one.trans_le hs.large) hA hn hp (vac L T)

theorem two_cuts (hs : Chain S M) (hi : InvertibleChain S)
    (ha : 0 < a) (hb : a < b) (hl : b < L) :
    fraction M ^ 2 * expected (S a b) (vac L (Set.Ico a b)) ≤
      expected (S 0 L) (vac L (Set.Ico a b)) := by
  have h₁ := cut_mass hs hi ha (hb.trans hl) le_rfl (Set.Ico a b)
  have h₂ := cut_mass hs hi hb hl le_rfl (Set.Ico a b)
  rw [hs.right_expected hi ha (hb.trans hl) le_rfl
    (vac_local.mono Set.Ico_subset_Ici_self)] at h₁
  rw [hs.left_expected hi hb hl le_rfl (vac_local.mono Set.Ico_subset_Iio_self)] at h₂
  rw [sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left h₂ (fraction_pos (zero_lt_one.trans_le hs.large)).le).trans h₁

def coldFactor (J Δ W β : ℝ) := fraction (maxFactor J Δ W β) ^ 2 * exp (-β*(6*W))

theorem coldFactor_pos (J Δ : ℝ) (hw : 0 ≤ W) (hβ : 0 ≤ β) :
    0 < coldFactor J Δ W β :=
  mul_pos (sq_pos_of_pos (fraction_pos (zero_lt_one.trans_le (maxFactor_one J Δ hw hβ)))) (exp_pos _)

/-- Lower-bounds the Gibbs vacuum weight on an interval of arbitrary length `m`
inside arbitrary bounded exterior fields, with temperature entering only through
`coldFactor`. -/
theorem local_population (ha : 0 < a) (hm : 0 < m) (hl : a+m < L)
    (hg : 4*coupling J Δ ≤ W) (hh : ∀ j, |h j| ≤ W) (hβ : 0 ≤ β)
    (hf : ∀ j < m, j ≠ l → j ≠ r → 4*coupling J Δ ≤ h (a+j)) :
    coldFactor J Δ W β / 2^m ≤ avg J Δ h β (vac L (Set.Ico a (a+m))) := by
  let f (j : ℕ) := h (a+j)
  have hw := (abs_nonneg _).trans (hh 0)
  have he := vacuum_mass (h := f) hw hg (fun j _ => (abs_le.mp (hh _)).1) hf hβ
  rw [avg,← state_mean] at he ⊢
  rw [coldFactor,mul_div_assoc]
  apply (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans
  rw [← embed_state hl.le J Δ (g := f) (h := h) (fun _ _ => rfl) hm, embed_vac]
  exact two_cuts (thermal_chain J Δ hh ⟨hβ,le_refl β⟩) (half_invertible J Δ h β)
    ha (by omega) hl

theorem contains_vac (hQ : Pᵀ * vac L T = vac L T) :
    vac L T ≤ Pᵀ*P := by
  have he := congrArg Matrix.transpose hQ
  rw [transpose_mul,vac_tpose,transpose_transpose] at he
  have hs := self_psd (P-vac L T)
  rw [transpose_sub,vac_tpose,sub_mul,mul_sub,mul_sub,hQ,he,vac_sq,sub_self,sub_zero] at hs
  exact sub_nonneg.mp hs

end Band

end XXZ
