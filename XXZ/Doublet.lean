module

public import XXZ.Transfer

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


theorem lip_continuous {S : Set ℝ} {K : ℝ} {f : ℝ → ℝ} (hk : 0 ≤ K)
    (hf : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ K*|x-y|) :
    ContinuousOn f S := by
  apply LipschitzOnWith.continuousOn (K := ⟨K,hk⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq]
  exact hf x hx y hy

theorem Medium.transfer_lip {F : Wells} {t : ℝ} {V : ℕ → ℝ} {i j : ℕ} {e e' : ℝ}
    (hm : Medium F t V) (hj : F.well j) (he : e ∈ windowE) (he' : e' ∈ windowE) :
    |transfer F t V j i e - transfer F t V j i e'| ≤ (1/1000)*|e-e'| :=
  (hm.transfer_change he hj he' i).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hm.tiny]) (abs_nonneg _))

theorem Medium.transfer_cont {F : Wells} {t : ℝ} {V : ℕ → ℝ} {j : ℕ}
    (hm : Medium F t V) (hj : F.well j) (i : ℕ) : ContinuousOn (transfer F t V j i) windowE :=
  lip_continuous (by norm_num : (0:ℝ) ≤ 1/1000) (fun _ h₁ _ h₂ => hm.transfer_lip hj h₁ h₂)

theorem Medium.center {F : Wells} {t : ℝ} {V : ℕ → ℝ}
    (hm : Medium F t V) (hv : V F.l ∈ Set.Icc (-995/1000:ℝ) (-971/1000)) :
    ∃ o ∈ Set.Icc (-996/1000:ℝ) (-970/1000), V F.l = o + transfer F t V F.l F.l o := by
  let a := (-996/1000:ℝ)
  let b := (-970/1000:ℝ)
  have hw : Set.Icc a b ⊆ windowE := Set.Icc_subset_Icc (by unfold a; norm_num) (by unfold b; norm_num)
  have hab : a ≤ b := by unfold a b; norm_num
  have hl : F.well F.l := Or.inl rfl
  have hf : ContinuousOn (fun e => e + transfer F t V F.l F.l e) (Set.Icc a b) :=
    continuousOn_id.add ((hm.transfer_cont hl _).mono hw)
  have h₁ := hm.diagonal_bound (hw ⟨le_rfl,hab⟩) hl
  have h₂ := hm.transfer_pos (hw ⟨hab,le_rfl⟩) hl F.l
  obtain ⟨o,ho,he⟩ := intermediate_value_Icc hab hf (show V F.l ∈ Set.Icc
      (a + transfer F t V F.l F.l a) (b + transfer F t V F.l F.l b) from
    ⟨by unfold a at *; nlinarith only [h₁,hm.pos,hm.tiny,hv.1],
     by unfold b at *; linarith only [hv.2,h₂]⟩)
  exact ⟨o,ho,he.symm⟩

/-- Reduced two-well one-spin-wave system on an open interval; only the
right-well diagonal entry is varied when tuning the level splitting. -/
structure Doublet where
  F : Wells
  t : ℝ
  V : ℕ → ℝ
  o : ℝ
  x : ℝ
  med : Medium F t V
  level : o ∈ Set.Icc (-996/1000:ℝ) (-970/1000)
  chosen : V F.l = o + transfer F t V F.l F.l o
  pos : 0 < x
  small : x ≤ 1/10000
  spaced : t^F.sep ≤ x/256

namespace Doublet

variable (D : Doublet) {e e' z : ℝ}

def A (e : ℝ) := D.o - e + (transfer D.F D.t D.V D.F.l D.F.l D.o -
    transfer D.F D.t D.V D.F.l D.F.l e)
def B (z e : ℝ) := z + (D.o - e + (transfer D.F D.t D.V D.F.r D.F.r D.o -
    transfer D.F D.t D.V D.F.r D.F.r e))
def forward := transfer D.F D.t D.V D.F.l D.F.r
def backward := transfer D.F D.t D.V D.F.r D.F.l
def prod (e : ℝ) := D.forward e * D.backward e
def determinant (z e : ℝ) := D.A e * D.B z e - D.prod e
def scan := Set.Icc (D.x/2) (3*D.x/2)
def band := Set.Icc (D.o-D.x/8) (D.o+2*D.x)
def below := Set.Icc (D.o-D.x/8) D.o
def above := Set.Icc (D.o+D.x/4) (D.o+2*D.x)

theorem left_site : D.F.well D.F.l := Or.inl rfl
theorem right_site : D.F.well D.F.r := Or.inr rfl

theorem band_sub : D.band ⊆ windowE := by
  apply Set.Icc_subset_Icc <;> linarith only [D.level.1,D.level.2,D.small]

theorem below_sub : D.below ⊆ D.band := Set.Icc_subset_Icc le_rfl (by linarith only [D.pos])
theorem above_sub : D.above ⊆ D.band := Set.Icc_subset_Icc (by linarith only [D.pos]) le_rfl

theorem center_mem : D.o ∈ windowE :=
  D.band_sub ⟨by linarith only [D.pos],by linarith only [D.pos]⟩

theorem forward_range (he : e ∈ windowE) :
    (D.t/2)^D.F.sep ≤ D.forward e ∧ D.forward e ≤ D.x/128 :=
  ⟨D.med.transfer_lower he, (D.med.transfer_upper he D.left_site D.right_site D.F.order.ne').trans
    (by linarith only [D.spaced])⟩

theorem backward_range (he : e ∈ windowE) :
    0 ≤ D.backward e ∧ D.backward e ≤ D.x/128 :=
  ⟨D.med.transfer_pos he D.right_site _, (D.med.transfer_upper he D.right_site D.left_site
    D.F.order.ne).trans (by linarith only [D.spaced])⟩

theorem prod_range (he : e ∈ windowE) :
    0 ≤ D.prod e ∧ D.prod e ≤ D.x^2/16384 := by
  have h₁ := D.med.transfer_pos he D.left_site D.F.r
  have h₂ := D.backward_range he
  exact ⟨mul_nonneg h₁ h₂.1,(mul_le_mul (D.forward_range he).2 h₂.2 h₂.1
    (by linarith only [D.pos])).trans_eq (by ring)⟩

theorem continuous_det (z : ℝ) : ContinuousOn (D.determinant z) windowE := by
  have ha : ContinuousOn D.A windowE :=
    (continuousOn_const.sub continuousOn_id).add
      (continuousOn_const.sub (D.med.transfer_cont D.left_site D.F.l))
  have hb : ContinuousOn (D.B z) windowE :=
    continuousOn_const.add ((continuousOn_const.sub continuousOn_id).add
      (continuousOn_const.sub (D.med.transfer_cont D.right_site D.F.r)))
  exact (ha.mul hb).sub ((D.med.transfer_cont D.left_site D.F.r).mul
    (D.med.transfer_cont D.right_site D.F.l))

theorem near (he : e ∈ D.band) (z : ℝ) :
    |D.A e - (D.o-e)| ≤ D.x/100 ∧ |D.B z e - (z+(D.o-e))| ≤ D.x/100 := by
  have h₀ : (1/1000:ℝ)*|D.o-e| ≤ D.x/100 := by
    have hex : |D.o-e| ≤ 2*D.x := abs_le.mpr
      ⟨by linarith only [he.2],by linarith only [he.1,D.pos]⟩
    linarith only [hex,D.pos]
  rw [A,B,add_sub_cancel_left,add_sub_add_left_eq_sub,add_sub_cancel_left]
  exact ⟨(D.med.transfer_lip D.left_site D.center_mem (D.band_sub he)).trans h₀,
    (D.med.transfer_lip D.right_site D.center_mem (D.band_sub he)).trans h₀⟩

end Doublet

end Band

end XXZ
