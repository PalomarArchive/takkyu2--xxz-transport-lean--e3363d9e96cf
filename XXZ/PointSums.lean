module

public import XXZ.Polynomial

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real

theorem collect_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℝ) :
    collect xs (fun x => collect ys (f x)) =
      collect ys (fun y => collect xs (fun x => f x y)) := by
  induction xs with
  | nil => simp only [collect_nil,collect_zero]
  | cons x xs ih =>
    simp only [collect_cons,collect_add,ih]

theorem collect_sum {α β : Type*} (xs : List α) (s : Finset β) (f : α → β → ℝ) :
    collect xs (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, collect xs (fun x => f x i) := by
  induction xs <;> simp_all [sum_add_distrib]

theorem collect_filter_le {α : Type*} (xs : List α) (p : α → Bool) {f : α → ℝ}
    (hf : ∀ x ∈ xs, 0 ≤ f x) : collect (xs.filter p) f ≤ collect xs f := by
  rw [collect_filter]
  refine collect_le fun x hx => ?_
  split
  · exact le_rfl
  exact hf _ hx

theorem width_loss {a δ : ℝ} (ha : 0 ≤ a) (hd : 0 < δ) :
    (a+1) ≤ (1+δ⁻¹)*exp (δ*a) := by
  have h₁ := add_one_le_exp (δ*a)
  have h₂ : 1 ≤ exp (δ*a) := one_le_exp_iff.mpr (mul_nonneg hd.le ha)
  have h₃ : a ≤ δ⁻¹*exp (δ*a) := by
    rw [le_inv_mul_iff₀ hd]
    linarith
  rw [add_mul,one_mul]
  linarith

namespace Atom

variable {m i : ℕ} {lam s r t δ A B : ℝ} {us vs : List (Atom m)} {u : Atom m}

theorem point_here (h : i ∈ u.tile.seg.points) (lam s : ℝ) :
    point lam s i u = weigh lam s u := ite_eq_left h

theorem point_away (h : i ∉ u.tile.seg.points) (lam s : ℝ) :
    point lam s i u = 0 := ite_eq_right h

theorem weigh_shift (u : Atom m) (lam r s : ℝ) :
    weigh lam s u = exp ((s-r)*u.tile.seg.width) * weigh lam r u := by
  rw [weigh,weigh,← mul_assoc,← exp_add]
  congr 2
  ring

theorem point_shift (u : Atom m) (lam r s : ℝ) (i : ℕ) :
    point lam s i u = exp ((s-r)*u.tile.seg.width) * point lam r i u := by
  unfold point
  split
  · exact weigh_shift u _ _ _
  rw [mul_zero]

theorem point_mono (h : r ≤ s) (lam : ℝ) (i : ℕ) (u : Atom m) :
    point lam r i u ≤ point lam s i u := by
  rw [point_shift u lam s r]
  exact mul_le_of_le_one_left (point_nonneg _ _ _ _) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Nat.cast_nonneg _)))

theorem point_drop (h : r ≤ s) (lam : ℝ) (i : ℕ) (u : Atom m) :
    point lam r i u ≤ exp (r-s) * point lam s i u := by
  rw [point_shift u lam s r]
  apply mul_le_mul_of_nonneg_right _ (point_nonneg _ _ _ _)
  have hw : (1:ℝ) ≤ u.tile.seg.width := by exact_mod_cast u.tile.seg.width_pos
  exact exp_le_exp.mpr (by nlinarith)

theorem point_width (hd : 0 < δ) (h : r+δ ≤ s) (lam : ℝ) (i : ℕ) (u : Atom m) :
    (u.tile.seg.width+1:ℝ)*point lam r i u ≤ (1+δ⁻¹)*point lam s i u := by
  rw [point_shift u lam r s,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (point_nonneg _ _ _ _)
  refine (width_loss (Nat.cast_nonneg _) hd).trans ?_
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (by positivity)

namespace Small

theorem nonneg (h : Small lam s A us) : 0 ≤ A :=
  (collect_nonneg fun _ _ => point_nonneg _ _ _ _).trans (h 0)

theorem mono (h : Small lam s A us) (hab : A ≤ B) : Small lam s B us := fun i => (h i).trans hab

theorem lower (h : Small lam s A us) (hr : r ≤ s) : Small lam r A us :=
  fun i => (collect_le fun u _ => point_mono hr lam i u).trans (h i)

theorem drop (h : Small lam s A us) (hr : r ≤ s) :
    Small lam r (exp (r-s)*A) us := by
  intro i
  apply le_trans _ (mul_le_mul_of_nonneg_left (h i) (exp_pos _).le)
  rw [← mul_collect]
  exact collect_le fun u _ => point_drop hr lam i u

theorem append (h : Small lam s A us) (g : Small lam s B vs) : Small lam s (A+B) (us++vs) :=
  fun i => (collect_append _ _ _).trans_le (add_le_add (h i) (g i))

theorem filter (h : Small lam s A us) (p : Atom m → Bool) :
    Small lam s A (us.filter p) := fun i =>
  (collect_filter_le us p fun _ _ => point_nonneg _ _ i _).trans (h i)

theorem reflect (h : Small lam s A us) {c : ℝ} (hc : |c| = 1) :
    Small lam s A (Atom.reflect c us) := fun i => (reflect_point hc us _ _ _).trans_le (h i)

theorem scale (h : Small lam s A us) (c : ℝ) :
    Small lam s (|c| * A) (us.map (scaleBy c)) := by
  intro i
  rw [collect_map]
  simp only [scaleBy_point,mul_collect]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

theorem map_le (h : Small lam s A us) (f : Atom m → Atom m)
    (hb : 0 ≤ B) (hf : ∀ i u, point lam s i (f u) ≤ B*point lam s i u) :
    Small lam s (B*A) (us.map f) := by
  intro i
  rw [collect_map]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h i) hb)
  rw [← mul_collect]
  exact collect_le fun _ _ => hf _ _

theorem width (h : Small lam s A us) (hd : 0 < δ) (hs : r+δ ≤ s) (i : ℕ) :
    collect us (fun u => (u.tile.seg.width+1:ℝ)*point lam r i u) ≤ (1+δ⁻¹)*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (h i) (by positivity))
  rw [← mul_collect]
  exact collect_le fun u _ => point_width hd hs lam i u

end Small

end Atom

end XXZ
