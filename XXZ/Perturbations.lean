module

public import XXZ.FieldGaps

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

theorem exp_small {lam : ℝ} (hl : 64 ≤ lam) : exp (-lam) ≤ 1/64 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [add_one_le_exp lam]

theorem collect_measurable {m : ℕ} {α : Type*} {xs : List α} {f : Fields m → α → ℝ}
    (h : ∀ z ∈ xs, Measurable (fun a => f a z)) :
    Measurable (fun a => collect xs (f a)) := by
  induction xs with
  | nil => exact measurable_const
  | cons x xs ih =>
    exact (h x (by simp)).add (ih (fun y hy => h y (by simp [hy])))

namespace Atom

variable {m k : ℕ} {lam : ℝ} {u : Atom m} {us : List (Atom m)}
    {x : Tile} {s t : Config m} {I : Span}

structure Stock (lam : ℝ) (k : ℕ) (us : List (Atom m)) : Prop where
  valid : ∀ u ∈ us, u.Kept lam k
  small : Small lam (reserve k) (exp (-lam)) us

def adjust (I : Span) (s t : Config m) (a : Fields m) (u : Atom m) :=
  if I.covers u.tile.seg then shift s t a u else 0

def correction (us : List (Atom m)) (I : Span) (s t : Config m) (a : Fields m) :=
  collect us (adjust I s t a)

theorem Kept.adjust_change (hu : u.Kept lam k) (hl : 0 ≤ lam) (a : Fields m) (i : Fin m)
    (r v : ℝ) (I : Span) (s t : Config m) :
    |adjust I s t (Function.update a i r) u - adjust I s t (Function.update a i v) u| ≤
      point lam (reserve k) i.val u * |r-v| := by
  have hp := mul_nonneg (point_nonneg lam (reserve k) i.val u) (abs_nonneg (r-v))
  unfold adjust
  split
  · unfold shift
    rw [← sub_mul,abs_mul]
    by_cases hi : i.val ∈ u.tile.seg.points
    · rw [point,ite_eq_left hi]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Tile.effect_le _ _ _)).trans
        ((hu.size.change a i r v).trans (mul_le_mul_of_nonneg_right
          (hu.derivative hl (reserve_pos _).le) (abs_nonneg _)))
    rw [hu.size.based.same a hi,hu.size.based.same a hi,sub_self,abs_zero,zero_mul]
    exact hp
  rwa [sub_self,abs_zero]

theorem Stock.correction (h : Stock lam k us) (hl : 64 ≤ lam) (I : Span) (s t : Config m) :
    Regular I (1/2) (Atom.correction us I s t) := by
  constructor
  · apply collect_measurable
    intro u hu
    unfold adjust shift
    by_cases he : I.covers u.tile.seg
    · simp only [ite_eq_left he]
      exact (h.valid _ hu).size.meas.mul measurable_const
    simp only [ite_eq_right he]
    exact measurable_const
  · intro a b he
    apply collect_congr
    intro u hu
    unfold adjust shift
    split
    · rename_i hs
      rw [(h.valid _ hu).size.based.widen hs a b he]
    rfl
  · intro a i r v
    unfold Atom.correction
    rw [← collect_sub]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      ((h.small i.val).trans (show exp (-lam) ≤ 1/2 by linarith [exp_small hl])) (abs_nonneg _))
    rw [← collect_mul]
    exact abs_collect_le fun u hu =>
      (h.valid _ hu).adjust_change (by linarith) _ _ _ _ _ _ _

theorem Stock.regular (h : Stock lam k us) (hl : 64 ≤ lam) (hx : x.Acts s t)
    (hi : I.covers x.seg) : Regular I 2 (localGap us I s t) :=
  (((hx.field_regular.widen hi).add (h.correction hl I s t)).mono (by norm_num))

theorem Stock.test (h : Stock lam k us) (hl : 64 ≤ lam) (y : Tile) :
    Regular y.seg 2 (testGap us y) :=
  h.regular hl (y.canonical _) (.refl _)

theorem Stock.steep (h : Stock lam k us) (hl : 64 ≤ lam) {i : Fin m}
    (hi : x.flip i.val) : Steep (testGap us x) i :=
  field_steep (s := x.row m) (t := x.col m)
    (h.correction hl x.seg (x.row m) (x.col m)).change hi

theorem Stock.profile_regular (h : Stock lam k us) (hl : 64 ≤ lam)
    (hx : x.Acts s t) {a b : ℕ} (hi : I.covers (x.seg.around a b)) :
    Regular I 2 (fun u => profile us x.seg s t u a b) := by
  simp only [profile_eq]
  exact (h.regular hl hx (x.seg.around_covers a b)).widen hi

variable {y : Tile}

theorem testGap_symm {a : Fields m} (hu : remain (gain lam k) (testGap us y a) ≠ 0)
    : |testGap us y a| ≤ 2*fee lam k ∧ |testGap us y.rev a| ≤ 2*fee lam k := by
  have hp := gain_pos lam k
  have hh := remain_low hp.le hu
  rw [testGap_rev,abs_neg,and_self]
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm,gain_fee,mul_one]
  exact hh.le

end Atom

end XXZ
