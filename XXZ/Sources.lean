module

public import XXZ.Profiles

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

namespace Atom

variable {m k t q : ℕ} {lam : ℝ} {O : Oracle m} {u v : Atom m}
    {ds : List (Atom m)} {y : Tile} {f : Scalar m} {b : ℝ}

/-- A partial product in one stage. The exponent has not yet been
decreased for inverses. The arity q includes attached diagonal inputs. -/
structure Source (lam : ℝ) (k : ℕ) (O : Oracle m) (t q : ℕ) (u : Atom m) : Prop where
  fits : u.tile.fits m
  neutral : u.tile.Neutral m
  size : Sized u.tile.seg (gain lam k) u.bound u.coeff
  credit : 28*u.tile.seg.width + 10*(t*wave k) ≤ u.fund
  inputs : ∀ a, u.coeff a ≠ 0 →
    ∃ xs, Parents (O.fired lam a) k t u.tile u.fund xs ∧ xs.length ≤ q

def Accurate (lam : ℝ) (O : Oracle m) (u : Atom m) :=
  ∀ a : Fields m, u.TrueAt (O.fired lam a) a

theorem Accurate.later (h : u.Accurate lam O) (hr : u.rank ≤ k)
    (hs : Stock lam k ds) (hl : 64 ≤ lam) : u.Accurate lam (hs.install hl O) :=
  fun a hn => hs.keep_history hl _ hr _ (h a hn)

theorem Source.mono (hu : u.Source lam k O t q) {r : ℕ} (h : q ≤ r) :
    u.Source lam k O t r := by
  refine ⟨hu.fits,hu.neutral,hu.size,hu.credit,?_⟩
  intro a ha
  obtain ⟨xs,hx,hn⟩ := hu.inputs a ha
  exact ⟨xs,hx,hn.trans h⟩

def seed (u : Atom m) (y : Tile) := {u with tile := y}

theorem Kept.seed (hu : u.Kept lam k) (hr : u.rank = k) (hc : u.Accurate lam O)
    (hl : 0 ≤ lam) (he : u.tile.Beneath y)
    (hp : y.seg = u.tile.seg.padded m (radius k)) :
    (Atom.seed u y).Source lam k O 1 1 := by
  have hw : (y.seg.width:ℝ) ≤ u.tile.seg.width + wave k/14 := by
    rw [hp]
    exact Span.padded_bound _ _ _
  refine ⟨?_,he.neutral hu.neutral,(hu.size_at hl).widen he.1,?_,?_⟩
  · change y.fits m
    rw [Tile.fits,hp]
    exact Span.padded_fits hu.fits _
  · have hs : 28*u.tile.seg.width + 12*wave u.rank ≤ u.fund := hu.sane
    rw [hr] at hs
    change 28*y.seg.width + _ ≤ u.fund
    rw [Nat.cast_one]
    linarith only [hw,hs]
  · exact fun a ha => ⟨[u.toStamp],Parents.start (hc a ha) hr he hw,le_rfl⟩

/-- Multiplies a partial product by a scalar coefficient supported on the
current interval. -/
def boost (u : Atom m) (f : Scalar m) (b : ℝ) (hb : 0 ≤ b) : Atom m :=
  {u with coeff := fun a => u.coeff a * f a
          bound := 2*u.bound*b
          nonneg := mul_nonneg (mul_nonneg (by norm_num) u.nonneg) hb}

theorem Source.boost (hu : u.Source lam k O t q) (hf : Sized u.tile.seg (gain lam k) b f)
    (hb : 0 ≤ b) : (u.boost f b hb).Source lam k O t q :=
  ⟨hu.fits,hu.neutral,hu.size.mul hf,hu.credit,
    fun a ha => hu.inputs a (mul_ne_zero_iff.mp ha).1⟩

def bright (lam : ℝ) (k : ℕ) (ds : List (Atom m)) (u : Atom m) :=
  u.boost (fun a => switch (gain lam k) (testGap ds u.tile a)) 2 (by norm_num)

def dark (lam : ℝ) (k : ℕ) (ds : List (Atom m)) (u : Atom m) :=
  u.boost (fun a => remain (gain lam k) (testGap ds u.tile a)) 2 (by norm_num)

theorem Source.bright (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam) :
    (u.bright lam k ds).Source lam k O t q :=
  hu.boost ((hs.test hl _).switch (gain_pos _ _).le) _

theorem Source.dark (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam) :
    (u.dark lam k ds).Source lam k O t q :=
  hu.boost ((hs.test hl _).remain (gain_pos _ _).le) _

def dress (u v : Atom m) : Atom m where
  tile := u.tile.attach v.tile
  rank := u.rank
  fund := u.fund + v.fund
  coeff a := u.coeff a * (v.tile.delta (u.tile.attach v.tile) m * v.coeff a)
  bound := 2*u.bound*v.bound
  nonneg := mul_nonneg (mul_nonneg (by norm_num) u.nonneg) v.nonneg

def live (u v : Atom m) : Prop := v.tile.delta (u.tile.attach v.tile) m ≠ 0

theorem live.touches (h : u.live v) : u.tile.seg.touches v.tile.seg := Tile.attached_touches h

theorem Source.dress (hu : u.Source lam k O t q) (hv : v.Kept lam k)
    (hc : v.Accurate lam O) (hl : 0 ≤ lam) (hd : v.tile.diagonal) (hne : u.live v) :
    (u.dress v).Source lam k O t (q+1) := by
  have hm := Tile.attach_fits hu.fits hv.fits
  have he := u.tile.beneath_attach v.tile
  refine ⟨hm,he.neutral hu.neutral,?_,?_,?_⟩
  · have hs := (hv.size_at hl).scale (v.tile.delta (u.tile.attach v.tile) m)
    have hb := mul_le_of_le_one_left hv.size.nonneg
      (show |v.tile.delta (u.tile.attach v.tile) m| ≤ 1 from Tile.effect_le _ _ _)
    exact (hu.size.widen he.1).mul ((hs.mono (gain_pos _ _).le hb).widen (Span.env_right _ _))
  · have hw : ((u.tile.seg.envelope v.tile.seg).width:ℝ) ≤
        u.tile.seg.width + (v.tile.seg.width:ℝ) := by exact_mod_cast hne.touches.width
    have ha : 28*v.tile.seg.width + 12*wave v.rank ≤ v.fund := hv.sane
    change 28*(u.tile.seg.envelope v.tile.seg).width + _ ≤ u.fund+v.fund
    linarith only [hw,hu.credit,ha,wave_one v.rank]
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
    obtain ⟨xs,hx,hs⟩ := hu.inputs a h₁
    exact ⟨v.toStamp::xs,Tile.attach_parents hx (hc a (mul_ne_zero_iff.mp h₂).2)
      hv.rank hd hm hne,Nat.succ_le_succ hs⟩

def done (u : Atom m) (k t : ℕ) : Atom m :=
  ⟨finish k t u.tile u.fund,u.coeff,u.bound,u.nonneg⟩

theorem Source.done (hu : u.Source lam k O t q) (hl : 0 ≤ lam) :
    (u.done k t).Good lam :=
  ⟨hu.fits,hu.neutral,hu.size.relax (gain_mono hl (Nat.le_succ _))⟩

theorem Source.many (hu : u.Source lam k O t q) (ht : 2 ≤ t) (hq : q ≤ 3*t) :
    (u.done k t).Accurate lam O := by
  intro a hn
  obtain ⟨xs,hx,hl⟩ := hu.inputs a hn
  exact hx.many ht (hl.trans hq)

theorem dark_accurate (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hu : u.Kept lam k) (hr : u.rank = k) (hd : ¬u.tile.diagonal)
    (hc : u.Accurate lam O) (he : u.tile.Beneath y)
    (hp : y.seg = u.tile.seg.padded m (radius k)) :
    (((u.seed y).dark lam k ds).done k 1).Accurate lam (hs.install hl O) := by
  intro a hn
  have hm : y.fits m := by rw [Tile.fits,hp]; exact Span.padded_fits hu.fits _
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  exact hs.slow_history hl O hr hm he hp hd a (hc a h₁) h₂

end Atom

end XXZ
