module

public import XXZ.Parents

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- Random variables on the normalized finite field box. The estimates
below hold on the whole Euclidean space, including near cutoffs. -/
abbrev Fields (m : ℕ) := Fin m → ℝ
abbrev Scalar (m : ℕ) := Fields m → ℝ

variable {m i : ℕ} {I J : Span} {f g : Scalar m} {d d' b c : ℝ}

def Based (I : Span) (f : Scalar m) : Prop :=
  ∀ x y : Fields m, (∀ j : Fin m, j.val ∈ I.points → x j = y j) → f x = f y

def Changes (b : ℝ) (f : Scalar m) : Prop :=
  ∀ (x : Fields m) (i : Fin m) (u v : ℝ),
    |f (Function.update x i u) - f (Function.update x i v)| ≤ b * |u-v|

structure Regular (I : Span) (b : ℝ) (f : Scalar m) : Prop where
  meas : Measurable f
  based : Based I f
  change : Changes b f

/-- d pays for one derivative in a product, independently of the number
of inverse factors. b controls the coefficient itself. -/
structure Sized (I : Span) (d b : ℝ) (f : Scalar m) : Prop extends Regular I (d*b) f where
  size : ∀ x, |f x| ≤ b

theorem Based.widen (hf : Based I f) (h : J.covers I) : Based J f :=
  fun x y he => hf x y (fun i hi => he i (h.points hi))

theorem Based.same (hf : Based I f) (x : Fields m) {j : Fin m}
    (hi : j.val ∉ I.points) (u : ℝ) : f (Function.update x j u) = f x := by
  apply hf
  intro t ht
  exact Function.update_of_ne (by rintro rfl; contradiction) _ _

theorem Changes.mono (hf : Changes b f) (h : b ≤ c) : Changes c f :=
  fun x j u v => (hf x j u v).trans (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem Changes.add (hf : Changes b f) (hg : Changes c g) :
    Changes (b+c) (fun x => f x + g x) := by
  intro x i u v
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf _ _ _ _) (hg _ _ _ _))

theorem Changes.neg (hf : Changes b f) : Changes b (fun x => -f x) := by
  intro x i u v
  rw [neg_sub_neg,abs_sub_comm]
  exact hf _ _ _ _

theorem Changes.sub (hf : Changes b f) (hg : Changes c g) :
    Changes (b+c) (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Changes.scale (hf : Changes b f) (r : ℝ) :
    Changes (|r| * b) (fun x => r*f x) := by
  intro x i u v
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf _ _ _ _) (abs_nonneg _)

namespace Regular

theorem mono (hf : Regular I b f) (h : b ≤ c) : Regular I c f :=
  ⟨hf.meas,hf.based,hf.change.mono h⟩

theorem widen (hf : Regular I b f) (h : J.covers I) : Regular J b f :=
  ⟨hf.meas,hf.based.widen h,hf.change⟩

theorem const (m : ℕ) (I : Span) (a : ℝ) : Regular I 0 (fun _ : Fields m => a) :=
  ⟨measurable_const,fun _ _ _ => rfl,fun _ _ _ _ => by simp⟩

theorem add (hf : Regular I b f) (hg : Regular I c g) :
    Regular I (b+c) (fun x => f x+g x) :=
  ⟨hf.meas.add hg.meas,fun x y h => congrArg₂ _ (hf.based x y h) (hg.based x y h),
    hf.change.add hg.change⟩

theorem sub (hf : Regular I b f) (hg : Regular I c g) :
    Regular I (b+c) (fun x => f x-g x) :=
  ⟨hf.meas.sub hg.meas,fun x y h => congrArg₂ _ (hf.based x y h) (hg.based x y h),
    hf.change.sub hg.change⟩

theorem scale (hf : Regular I b f) (r : ℝ) : Regular I (|r| * b) (fun x => r*f x) :=
  ⟨measurable_const.mul hf.meas,fun x y h => congrArg (r * ·) (hf.based x y h),hf.change.scale r⟩

theorem comp (hf : Regular I b f) {p : ℝ → ℝ} (hm : Measurable p) (hc : 0 ≤ c)
    (hl : ∀ x y, |p x - p y| ≤ c*|x-y|) : Regular I (c*b) (fun x => p (f x)) :=
  ⟨hm.comp hf.meas,fun _ _ e => congrArg p (hf.based _ _ e),
    fun x i u v => (hl _ _).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hf.change x i u v) hc)⟩

end Regular

namespace Sized

theorem nonneg (hf : Sized I d b f) : 0 ≤ b := (abs_nonneg _).trans (hf.size 0)

theorem const (m : ℕ) (I : Span) (hd : 0 ≤ d) (ha : |c| ≤ b) :
    Sized I d b (fun _ : Fields m => c) :=
  ⟨(Regular.const _ _ _).mono (mul_nonneg hd ((abs_nonneg _).trans ha)),fun _ => ha⟩

theorem mono (hf : Sized I d b f) (hd : 0 ≤ d) (hb : b ≤ c) : Sized I d c f :=
  ⟨hf.toRegular.mono (mul_le_mul_of_nonneg_left hb hd),fun x => (hf.size x).trans hb⟩

theorem relax (hf : Sized I d b f) (h : d ≤ d') : Sized I d' b f :=
  ⟨hf.toRegular.mono (mul_le_mul_of_nonneg_right h hf.nonneg),hf.size⟩

theorem widen (hf : Sized I d b f) (h : J.covers I) : Sized J d b f :=
  ⟨hf.toRegular.widen h,hf.size⟩

theorem neg (hf : Sized I d b f) : Sized I d b (fun x => -f x) :=
  ⟨⟨hf.meas.neg,fun _ _ e => congrArg Neg.neg (hf.based _ _ e),hf.change.neg⟩,
    fun x => by rw [abs_neg]; exact hf.size x⟩

theorem scale (hf : Sized I d b f) (a : ℝ) : Sized I d (|a| * b) (fun x => a*f x) := by
  refine ⟨(hf.toRegular.scale _).mono (by apply le_of_eq; ring),fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.size _) (abs_nonneg _)

theorem add (hf : Sized I d b f) (hg : Sized I d c g) :
    Sized I d (b+c) (fun x => f x+g x) :=
  ⟨(hf.toRegular.add hg.toRegular).mono (by rw [mul_add]),
    fun x => (abs_add_le _ _).trans (add_le_add (hf.size _) (hg.size _))⟩

theorem sub (hf : Sized I d b f) (hg : Sized I d c g) :
    Sized I d (b+c) (fun x => f x-g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem mul (hf : Sized I d b f) (hg : Sized I d c g) :
    Sized I d (2*b*c) (fun x => f x*g x) := by
  have hb := hf.nonneg
  have hc := hg.nonneg
  refine ⟨⟨hf.meas.mul hg.meas,fun x y h => congrArg₂ (·*·) (hf.based x y h) (hg.based x y h),?_⟩,?_⟩
  · intro x i u v
    let s := Function.update x i u
    let t := Function.update x i v
    rw [show f s*g s - f t*g t = (f s-f t)*g s + f t*(g s-g t) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    apply (add_le_add
      (mul_le_mul (hf.change x i u v) (hg.size s) (abs_nonneg _)
        ((abs_nonneg _).trans (hf.change x i u v)))
      (mul_le_mul (hf.size t) (hg.change x i u v) (abs_nonneg _) hb)).trans
    apply le_of_eq
    ring
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hf.size _) (hg.size _) (abs_nonneg _) hb).trans (by nlinarith)

end Sized

end XXZ
