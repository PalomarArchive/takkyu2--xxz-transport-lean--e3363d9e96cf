module

public import XXZ.Screen

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a b c d p q k n m l r : ℕ} {A B C X Y U V : Op L} {S T G : Set ℕ}
  {κ J Δ W ε η : ℝ} {h : ℕ → ℝ}

theorem screen_comm (hi : Disjoint S T) (hx : Local S X) :
    Commute X (vac L T) := hx.commute vac_local hi

theorem hold_product (hx : ‖vac L S * X - X‖ ≤ ε) (hy : ‖vac L T * Y - Y‖ ≤ η)
    (hn : ‖X‖ ≤ 1) (hm : ‖Y‖ ≤ 1) (hc : Commute X (vac L T)) :
    ‖vac L (S ∪ T) * (X*Y) - X*Y‖ ≤ ε+η := by
  rw [vac_union]
  have e : vac L S * vac L T * (X*Y) - X*Y =
      (vac L S * X - X) * Y + vac L S * X * (vac L T * Y - Y) := by
    rw [sub_mul,mul_sub,← mul_assoc _ (vac L T),mul_assoc (vac L S) X (vac L T),hc.eq]
    simp only [mul_assoc]
    abel
  rw [e]
  exact sum_le_pair (trim_right hx hm) (trim_left hy (one_prod vac_norm hn))

theorem hold_join (ha : a ≤ b) (hb : b ≤ c)
    (hx : ‖vac L (Set.Ico a b) * X - X‖ ≤ ε)
    (hy : ‖vac L (Set.Ico b c) * Y - Y‖ ≤ η)
    (hn : ‖X‖ ≤ 1) (hm : ‖Y‖ ≤ 1) (hc : Local (Set.Iio b) X) :
    ‖vac L (Set.Ico a c) * (X*Y) - X*Y‖ ≤ ε+η := by
  rw [← Set.Ico_union_Ico_eq_Ico ha hb]
  exact hold_product hx hy hn hm (screen_comm (by apply Set.disjoint_left.mpr; simp only [Set.mem_Iio,Set.mem_Ico]; omega) hc)

theorem seam_cost (hk : 0 < k) (hl : k < L) (ha : a ≤ k-1) (hb : k < b)
    (hs : Xᵀ = X) (he : ‖vac L (Set.Ico a b)*X-X‖ ≤ ε) :
    ‖liouv (link L J Δ k) X‖ ≤ 4*coupling J Δ*ε := by
  let P := vac L (Set.Ico a b)
  have h₁ : ‖X-X*P‖ ≤ ε := by
    rw [norm_sub_rev, ← norm_tpose, transpose_sub,transpose_mul,hs]
    simpa [P] using he
  let D := link L J Δ k - (Δ/4) • (1:Op L)
  have hb' : ‖D‖ ≤ 2*coupling J Δ := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_link _ _ _ _) le_rfl).trans ?_)
    rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    unfold coupling
    linarith [abs_nonneg J]
  have hd : D * P = 0 := by
    unfold D P
    rw [sub_mul,link_vac _ _ hk hl ha hb,smul_mul_assoc,one_mul,sub_self]
  have hd' : P * D = 0 := by
    unfold P D
    rw [mul_sub,vac_link _ _ hk hl ha hb,mul_smul_comm,mul_one,sub_self]
  have h₂ : ‖X-P*X‖ ≤ ε := (norm_sub_rev _ _).le.trans he
  have heq : liouv (link L J Δ k) X = D*(X-P*X) - (X-X*P)*D := by
    rw [mul_sub,sub_mul X (X*P) D,← mul_assoc D,hd,zero_mul,mul_assoc X P,hd',mul_zero,sub_zero,sub_zero]
    simp only [D,liouv,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,mul_one,one_mul]
    abel
  rw [heq]
  have h₃ := (norm_mul_le _ _).trans (mul_le_mul hb' h₂ (norm_nonneg _) ((norm_nonneg _).trans hb'))
  have h₄ := (norm_mul_le _ _).trans (mul_le_mul h₁ hb' (norm_nonneg _) ((norm_nonneg _).trans h₁))
  exact (norm_sub_le _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))

structure Plate (a b : ℕ) (A X : Op L) : Prop where
  loc : Local (Set.Ico a b) X
  symm : Xᵀ = X
  small : ‖X‖ ≤ 1
  keeps : X * vac L (Set.Ico a b) = vac L (Set.Ico a b)
  steady : Commute A X

theorem Wall.plate (hu : Wall J Δ h a b κ U) (ht : T ⊆ Set.Ico a b) :
    Plate a b (segH L J Δ h a b) (screened U T) :=
  ⟨hu.support ht,screened_tpose _ _,hu.small _,hu.keeps ht,hu.commutes _⟩

theorem vac_plate (J Δ : ℝ) (h : ℕ → ℝ) (ha : a < b) (hb : b ≤ L) :
    Plate a b (segH L J Δ h a b) (vac L (Set.Ico a b)) := by
  refine ⟨vac_local,vac_tpose,vac_norm,vac_sq,?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ha.le
  exact interval_vac hb (by omega)

theorem Plate.glue (ha : a ≤ b) (hb : b ≤ c)
    (hA : Local (Set.Ico a b) A) (hB : Local (Set.Ico b c) B)
    (hx : Plate a b A X) (hy : Plate b c B Y) :
    Plate a c (A+B) (X*Y) := by
  have hd : Disjoint (Set.Ico a b) (Set.Ico b c) := by
    apply Set.disjoint_left.mpr
    simp only [Set.mem_Ico]
    omega
  have sx : Set.Ico a b ⊆ Set.Ico a c := Set.Ico_subset_Ico le_rfl hb
  have sy : Set.Ico b c ⊆ Set.Ico a c := Set.Ico_subset_Ico ha le_rfl
  have ex : X * vac L (Set.Ico a c) = vac L (Set.Ico a c) := by
    rw [← vac_mul sx,← mul_assoc,hx.keeps]
  have ey : Y * vac L (Set.Ico a c) = vac L (Set.Ico a c) := by
    rw [← vac_mul sy,← mul_assoc,hy.keeps]
  refine ⟨(hx.loc.mono sx).mul (hy.loc.mono sy),?_,one_prod hx.small hy.small,?_,?_⟩
  · rw [transpose_mul,hx.symm,hy.symm,(hx.loc.commute hy.loc hd).eq]
  · rw [mul_assoc,ey,ex]
  exact (hx.steady.mul_right (hA.commute hy.loc hd)).add_left
    ((hB.commute hx.loc hd.symm).mul_right hy.steady)

theorem left_three (hc : Commute A Y) (hd : Commute A C)
    (hy : ‖Y‖ ≤ 1) (hz : ‖C‖ ≤ 1) (he : ‖liouv A X‖ ≤ ε) :
    ‖liouv A (X*Y*C)‖ ≤ ε := by
  rw [show liouv A (X*Y*C) = liouv A X * Y * C by
    rw [mul_assoc X Y C,liouv,liouv,mul_assoc _ Y C,sub_mul,mul_assoc X A,
        (hc.mul_right hd).eq,mul_assoc A X,mul_assoc X (Y*C)]]
  exact trim_right (trim_right he hy) hz

theorem right_three (hc : Commute A X) (hd : Commute A Y)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (he : ‖liouv A C‖ ≤ ε) :
    ‖liouv A (X*Y*C)‖ ≤ ε := by
  rw [show liouv A (X*Y*C) = X*Y*liouv A C by
    rw [liouv,liouv,← mul_assoc,(hc.mul_right hd).eq,mul_sub,mul_assoc (X*Y) A,mul_assoc (X*Y) C]]
  exact trim_left he (one_prod hx hy)

structure Prepared (J Δ : ℝ) (h : ℕ → ℝ) (a b p q : ℕ) (ε : ℝ) (X : Op L) : Prop where
  loc : Local (Set.Ico a b) X
  symm : Xᵀ = X
  small : ‖X‖ ≤ 1
  keeps : X * vac L (Set.Ico a b) = vac L (Set.Ico a b)
  near : ‖vac L (Set.Ico p q) * X - X‖ ≤ 2*ε
  steady : ‖liouv (H L J Δ h) X‖ ≤ 18*coupling J Δ*ε

end Band

end XXZ
