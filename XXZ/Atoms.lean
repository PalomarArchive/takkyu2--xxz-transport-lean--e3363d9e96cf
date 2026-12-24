module

public import XXZ.Padding

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical Matrix.Norms.L2Operator

def gain (lam : ℝ) (k : ℕ) := exp (lam*wave k)
def reserve (k : ℕ) := 5/wave k

theorem gain_pos (lam : ℝ) (k : ℕ) : 0 < gain lam k := exp_pos _

theorem gain_one {lam : ℝ} (hl : 0 ≤ lam) (k : ℕ) : 1 ≤ gain lam k :=
  one_le_exp_iff.mpr (mul_nonneg hl (zero_le_one.trans (wave_one k)))

theorem gain_mono {lam : ℝ} (hl : 0 ≤ lam) : Monotone (gain lam) :=
  fun _ _ h => exp_le_exp.mpr (mul_le_mul_of_nonneg_left (wave_mono h) hl)

theorem gain_fee (lam : ℝ) (k : ℕ) : gain lam k * fee lam k = 1 := by
  rw [gain,fee,← exp_add]
  ring_nf
  exact exp_zero

theorem reserve_pos (k : ℕ) : 0 < reserve k :=
  div_pos (by norm_num) (zero_lt_one.trans_le (wave_one k))

theorem reserve_next (k : ℕ) : reserve (k+1) = 4/wave k := by
  rw [reserve,wave_step]
  have hw : 0 < wave k := zero_lt_one.trans_le (wave_one k)
  field_simp

section Sums

variable {α β E : Type*}

def collect [AddMonoid E] (xs : List α) (f : α → E) := (xs.map f).sum

@[simp] theorem collect_nil [AddMonoid E] (f : α → E) : collect [] f = 0 := rfl

@[simp] theorem collect_cons [AddMonoid E] (x : α) (xs : List α) (f : α → E) :
    collect (x::xs) f = f x + collect xs f := rfl

theorem collect_append [AddMonoid E] (xs ys : List α) (f : α → E) :
    collect (xs++ys) f = collect xs f + collect ys f := by simp [collect]

theorem collect_map [AddMonoid E] (xs : List α) (f : α → β) (g : β → E) :
    collect (xs.map f) g = collect xs (fun x => g (f x)) := by simp [collect,Function.comp_def]

theorem collect_flat [AddMonoid E] (xs : List α) (f : α → List β) (g : β → E) :
    collect (xs.flatMap f) g = collect xs (fun x => collect (f x) g) := by
  induction xs <;> simp_all [collect_append]

theorem collect_filter [AddMonoid E] (xs : List α) (p : α → Bool) (f : α → E) :
    collect (xs.filter p) f = collect xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h,ih]

theorem collect_zero [AddMonoid E] (xs : List α) : collect xs (fun _ => (0:E)) = 0 := by
  induction xs <;> simp_all

theorem collect_congr [AddMonoid E] {xs : List α} {f g : α → E}
    (he : ∀ x ∈ xs, f x = g x) : collect xs f = collect xs g :=
  congrArg List.sum (List.map_congr_left he)

theorem collect_add [AddCommMonoid E] (xs : List α) (f g : α → E) :
    collect xs (fun a => f a + g a) = collect xs f + collect xs g := List.sum_map_add

theorem collect_sub [AddCommGroup E] (xs : List α) (f g : α → E) :
    collect xs (fun a => f a - g a) = collect xs f - collect xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [collect_cons,collect_cons,collect_cons,ih,add_sub_add_comm]

theorem collect_mul (xs : List α) (f : α → ℝ) (a : ℝ) :
    collect xs (fun x => f x * a) = collect xs f * a := Rect.sum_left _ _ _

theorem mul_collect (xs : List α) (f : α → ℝ) (a : ℝ) :
    collect xs (fun x => a * f x) = a * collect xs f := Rect.sum_right _ _ _

theorem collect_nonneg {xs : List α} {f : α → ℝ}
    (hf : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ collect xs f := by
  apply List.sum_nonneg
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact hf x hx

theorem collect_le {xs : List α} {f g : α → ℝ}
    (h : ∀ x ∈ xs, f x ≤ g x) : collect xs f ≤ collect xs g := by
  rw [← sub_nonneg,← collect_sub]
  exact collect_nonneg fun x hx => sub_nonneg.mpr (h x hx)

theorem abs_collect_le {xs : List α} {f g : α → ℝ}
    (h : ∀ x ∈ xs, |f x| ≤ g x) : |collect xs f| ≤ collect xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    exact (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy))))

theorem collect_finite [AddCommMonoid E] (s : Finset α) (f : α → E) :
    collect s.toList f = ∑ i ∈ s, f i := by simp [collect]

end Sums

/-- A coefficient, its uniform majorant, and the data used by pruning.
Intermediate products use the sum of input funds before charging the
current stage. -/
structure Atom (m : ℕ) extends Stamp where
  coeff : Scalar m
  bound : ℝ
  nonneg : 0 ≤ bound

namespace Atom

variable {m k : ℕ} {lam s : ℝ} {u : Atom m} {us : List (Atom m)} {a : Fields m}

def op (a : Fields m) (u : Atom m) : Op m := u.coeff a • u.tile.mat m
def value (us : List (Atom m)) (a : Fields m) := collect us (op a)

def weigh (lam s : ℝ) (u : Atom m) :=
  exp (lam*u.fund + s*u.tile.seg.width) * u.bound

def point (lam s : ℝ) (i : ℕ) (u : Atom m) :=
  if i ∈ u.tile.seg.points then u.weigh lam s else 0

def Small (lam s B : ℝ) (us : List (Atom m)) : Prop :=
  ∀ i : ℕ, collect us (point lam s i) ≤ B

theorem weigh_nonneg (u : Atom m) (lam s : ℝ) : 0 ≤ u.weigh lam s :=
  mul_nonneg (exp_pos _).le u.nonneg

theorem point_nonneg (lam s : ℝ) (i : ℕ) (u : Atom m) : 0 ≤ u.point lam s i := by
  unfold point
  split
  · exact u.weigh_nonneg _ _
  exact le_rfl

theorem point_le (u : Atom m) (lam s : ℝ) (i : ℕ) : u.point lam s i ≤ u.weigh lam s := by
  unfold point
  split
  · exact le_rfl
  exact u.weigh_nonneg _ _

structure Good (lam : ℝ) (u : Atom m) : Prop where
  fits : u.tile.fits m
  neutral : u.tile.Neutral m
  size : Sized u.tile.seg (gain lam u.rank) u.bound u.coeff

structure Kept (lam : ℝ) (k : ℕ) (u : Atom m) : Prop extends Good lam u where
  rank : u.rank ≤ k
  sane : u.toStamp.Sane

def TrueAt (f : Key → Prop) (a : Fields m) (u : Atom m) :=
  u.coeff a ≠ 0 → Realized f u.toStamp

theorem op_local (u : Atom m) (a : Fields m) :
    Local (↑u.tile.seg.points : Set ℕ) (op a u) := (u.tile.mat_local m).smul _

theorem Good.comm (h : u.Good lam) (a : Fields m) :
    Commute (op a u) (mag m) := h.neutral.smul_left _

theorem Good.norm_le (h : u.Good lam) (a : Fields m) : ‖op a u‖ ≤ u.bound := by
  exact (smul_le (h.size.size a) (u.tile.mat_norm m)).trans_eq (mul_one _)

theorem Kept.size_at (h : u.Kept lam k) (hl : 0 ≤ lam) :
    Sized u.tile.seg (gain lam k) u.bound u.coeff :=
  h.size.relax (gain_mono hl h.rank)

theorem Kept.weighted (h : u.Kept lam k) (hl : 0 ≤ lam) (hs : 0 ≤ s) :
    exp (28*lam*u.tile.seg.width+12*lam*wave u.rank) * u.bound ≤ u.weigh lam s := by
  apply mul_le_mul_of_nonneg_right _ u.nonneg
  apply exp_le_exp.mpr
  have ha : 28*u.tile.seg.width + 12*wave u.rank ≤ u.fund := h.sane
  linarith only [mul_le_mul_of_nonneg_left ha hl,mul_nonneg hs (Nat.cast_nonneg (α := ℝ) u.tile.seg.width)]

theorem Kept.derivative (h : u.Kept lam k) (hl : 0 ≤ lam) (hs : 0 ≤ s) :
    gain lam u.rank * u.bound ≤ u.weigh lam s := by
  apply le_trans _ (h.weighted hl hs)
  apply mul_le_mul_of_nonneg_right _ u.nonneg
  apply exp_le_exp.mpr
  have hw := mul_nonneg hl (zero_le_one.trans (wave_one u.rank))
  linarith only [hw,mul_nonneg hl (Nat.cast_nonneg (α := ℝ) u.tile.seg.width)]

end Atom

end XXZ
