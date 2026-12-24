module

public import XXZ.Chamber

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a b p q l c n m : ℕ} {J Δ κ ε : ℝ} {h : ℕ → ℝ} {X U V : Op L}

theorem seal_cost (ha : a < p) (hp : p < l) (hl : l < c)
    (hc : c < q) (hq : q < b) (hb : b ≤ L)
    (hx : Plate a b (segH L J Δ h a l + segH L J Δ h l c + segH L J Δ h c b) X)
    (he : ‖vac L (Set.Ico p q)*X - X‖ ≤ 2*ε)
    (hf : ‖liouv (link L J Δ a) X‖ ≤ coupling J Δ*ε)
    (hg : ‖liouv (link L J Δ b) X‖ ≤ coupling J Δ*ε) :
    Prepared J Δ h a b p q ε X := by
  refine ⟨hx.loc,hx.symm,hx.small,hx.keeps,he,?_⟩
  have sumH : segH L J Δ h a b =
      (segH L J Δ h a l + segH L J Δ h l c + segH L J Δ h c b) +
        (link L J Δ l + link L J Δ c) := by
    rw [segH_split J Δ h (k := l) (by omega) (by omega),
      segH_split J Δ h (a := l) (b := b) (k := c) hl.le (by omega)]
    abel
  have hs : liouv (segH L J Δ h a l + segH L J Δ h l c + segH L J Δ h c b) X = 0 :=
    sub_eq_zero.mpr hx.steady.eq
  rw [outer_split J Δ h (show a < b by omega) hb,add_liouv,outer_disjoint J Δ h hb hx.loc,
    add_zero,add_liouv,sumH,add_liouv,hs,zero_add,add_liouv,add_liouv]
  have h₁ := seam_cost (k := l) (J := J) (Δ := Δ) (by omega) (by omega) (by omega)
    (by omega) hx.symm he
  have h₂ := seam_cost (k := c) (J := J) (Δ := Δ) (by omega) (by omega) (by omega)
    (by omega) hx.symm he
  exact (sum_le_pair (sum_le_pair h₁ h₂) (sum_le_pair hf hg)).trans_eq (by ring)

/-- Seals two independently diagonalized guard intervals around a two-well
core, controlling all four seam and exterior boundary bonds by a single
exponential escape factor. -/
theorem seal_pair (ha : a+2*n+1 ≤ p) (hp : p < l) (hl : l < c)
    (hc : c < q) (hq : q+2*n+1 ≤ b) (hb : b ≤ L)
    (hu : Wall J Δ h a l κ U) (hv : Wall J Δ h c b κ V) :
    ∃ P : Op L, Prepared J Δ h a b p q (escape κ n) P := by
  let S := Set.Ico (p-n) l
  let T := Set.Ico c (q+n)
  let X := screened U S
  let Y := vac L (Set.Ico l c)
  let Z := screened V T
  have hx : Plate a l (segH L J Δ h a l) X := hu.plate
    (by apply Set.Ico_subset_Ico <;> omega)
  have hy : Plate l c (segH L J Δ h l c) Y := vac_plate _ _ _ hl (by omega)
  have hz : Plate c b (segH L J Δ h c b) Z := hv.plate
    (by apply Set.Ico_subset_Ico <;> omega)
  have hA := segH_local (L := L) J Δ h (show a < l by omega)
  have hB := segH_local (L := L) J Δ h hl
  have hC := segH_local (L := L) J Δ h (show c < b by omega)
  have hxy := Plate.glue (by omega) hl.le hA hB hx hy
  have hsum : Local (Set.Ico a c) (segH L J Δ h a l + segH L J Δ h l c) :=
    (hA.mono (Set.Ico_subset_Ico le_rfl hl.le)).add
      (hB.mono (Set.Ico_subset_Ico (by omega) le_rfl))
  have hall := Plate.glue (by omega) (by omega) hsum hC hxy hz
  refine ⟨X*Y*Z,seal_cost (by omega) hp hl hc (by omega) hb hall ?_ ?_ ?_⟩
  · have h₁ : ‖vac L (Set.Ico p l)*X-X‖ ≤ escape κ n := by
      apply hu.near (l := p) (r := l-1)
      all_goals intro i; simp only [S,grow,Set.mem_Ico,Set.mem_inter_iff,Set.mem_Icc]; omega
    have h₂ : ‖vac L (Set.Ico l c)*Y-Y‖ ≤ 0 := by simp [Y]
    have h₃ : ‖vac L (Set.Ico c q)*Z-Z‖ ≤ escape κ n := by
      apply hv.near (l := c) (r := q-1)
      all_goals intro i; simp only [T,grow,Set.mem_Ico,Set.mem_inter_iff,Set.mem_Icc]; omega
    have h₄ := hold_join hp.le hl.le h₁ h₂ hx.small hy.small
      (hx.loc.mono Set.Ico_subset_Iio_self)
    exact (hold_join (by omega) hc.le h₄ h₃ hxy.small hz.small
      (hxy.loc.mono Set.Ico_subset_Iio_self)).trans_eq (by ring)
  · have hu' : Local (Set.Icc (a-1) a) (link L J Δ a) :=
      link_local ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
    apply left_three (hu'.commute hy.loc ?_) (hu'.commute hz.loc ?_) hy.small hz.small
    · apply le_trans _ (mul_le_mul_of_nonneg_right (norm_link J Δ L a) (escape_pos κ n).le)
      apply hu.far (l := p-n) (r := l-1) _ hu'
      all_goals try apply Set.disjoint_left.mpr
      all_goals intro i; simp only [S,grow,Set.mem_Ico,Set.mem_inter_iff,Set.mem_Icc]; omega
    all_goals apply Set.disjoint_left.mpr; simp only [Set.mem_Icc,Set.mem_Ico]; omega
  · have hv' : Local (Set.Icc (b-1) b) (link L J Δ b) :=
      link_local ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
    apply right_three (hv'.commute hx.loc ?_) (hv'.commute hy.loc ?_) hx.small hy.small
    · apply le_trans _ (mul_le_mul_of_nonneg_right (norm_link J Δ L b) (escape_pos κ n).le)
      apply hv.far (l := c) (r := q+n-1) _ hv'
      all_goals try apply Set.disjoint_left.mpr
      all_goals intro i; simp only [T,grow,Set.mem_Ico,Set.mem_inter_iff,Set.mem_Icc]; omega
    all_goals apply Set.disjoint_left.mpr; simp only [Set.mem_Icc,Set.mem_Ico]; omega

end Band

end XXZ
