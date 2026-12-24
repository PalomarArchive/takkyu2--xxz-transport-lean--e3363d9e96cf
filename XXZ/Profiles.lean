module

public import XXZ.Schedules

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

namespace Rect
variable {m p q : ℕ} {I : Span} {d : ℝ} {D E : Profile}

theorem linear_congr (d : ℝ) (he : ∀ a ≤ p, ∀ b ≤ q, D a b = E a b) :
    linear d D p q = linear d E p q := by
  cases p <;> cases q <;> simp only [linear] <;>
    congr 1 <;> apply he <;> omega

theorem quadratic_congr (d : ℝ) (he : ∀ a ≤ p, ∀ b ≤ q, D a b = E a b) :
    quadratic d D p q = quadratic d E p q := by
  cases p <;> cases q <;> simp only [quadratic]
  congr 1 <;> apply he <;> omega

variable {f : Fields m → Profile}

theorem poly_bound (hd : 1 ≤ d) : 128*d^2 ≤ 12288*d^3 ∧ 384*d^2 ≤ 12288*d^3 := by
  have hp : 0 ≤ d^2 := sq_nonneg _
  have he := mul_le_mul_of_nonneg_right hd hp
  constructor <;> linarith

theorem linear_bound (hd : 1 ≤ d)
    (hf : ∀ a ≤ p, ∀ b ≤ q, Regular I 2 (fun u => f u a b)) :
    Sized I d (12288*d^3) (fun u => linear d (f u) p q) := by
  have hp := zero_le_one.trans hd
  match p,q with
  | 0,0 => exact Sized.const (c := 0) m I hp (by rw [abs_zero]; positivity)
  | 0,b+1 =>
    exact ((hf _ le_rfl b (Nat.le_succ _)).qOne (hf _ le_rfl _ le_rfl) hp).mono hp (poly_bound hd).1
  | a+1,0 =>
    exact ((hf a (Nat.le_succ _) _ le_rfl).qOne (hf _ le_rfl _ le_rfl) hp).mono hp (poly_bound hd).1
  | a+1,b+1 =>
    exact ((hf a (Nat.le_succ _) b (Nat.le_succ _)).qCorner (hf _ le_rfl b (Nat.le_succ _))
      (hf a (Nat.le_succ _) _ le_rfl) (hf _ le_rfl _ le_rfl) hp).mono hp (poly_bound hd).2

theorem quadratic_bound (hd : 1 ≤ d)
    (hf : ∀ a ≤ p, ∀ b ≤ q, Regular I 2 (fun u => f u a b)) :
    Sized I d (12288*d^3) (fun u => quadratic d (f u) p q) := by
  have hp := zero_le_one.trans hd
  match p,q with
  | 0,_ => exact Sized.const (c := 0) m I hp (by rw [abs_zero]; positivity)
  | _+1,0 => exact Sized.const (c := 0) m I hp (by rw [abs_zero]; positivity)
  | a+1,b+1 =>
    exact (hf a (Nat.le_succ _) b (Nat.le_succ _)).qPair (hf _ le_rfl b (Nat.le_succ _))
      (hf a (Nat.le_succ _) _ le_rfl) hp

end Rect

theorem Span.around_pair {I J K : Span} (hp : I.left-K.left < I.left-J.left)
    (hq : J.right-I.right < K.right-I.right) :
    I.around (I.left-J.left) (K.right-I.right) = (I.envelope J).envelope K := by
  apply Span.ext <;> simp only [Span.around,Span.envelope] <;> omega

namespace Atom

variable {m k p q : ℕ} {us : List (Atom m)} {x y : Tile} {s t : Config m} {lam : ℝ}

theorem profile_congr (hx : x.Acts s t) (hi : x.seg.covers (y.seg.around p q))
    (us : List (Atom m)) (a : Fields m) :
    ∀ i ≤ p, ∀ j ≤ q, profile us y.seg s t a i j =
      profile us y.seg (x.row m) (x.col m) a i j := by
  intro i hi' j hj
  rw [profile_eq,profile_eq]
  exact on_support hx (hi.trans (Span.around_mono hi' hj)) us a

theorem Stock.profile_all (h : Stock lam k us) (hl : 64 ≤ lam)
    (hy : y.Beneath x) (hi : x.seg.covers (y.seg.around p q)) :
    ∀ i ≤ p, ∀ j ≤ q, Regular x.seg 2
      (fun a => profile us y.seg (x.row m) (x.col m) a i j) :=
  fun _ ha _ hb => h.profile_regular hl (hy.acts (x.canonical _))
    (hi.trans (Span.around_mono ha hb))

theorem Stock.linear (h : Stock lam k us) (hl : 64 ≤ lam)
    (hy : y.Beneath x) (hi : x.seg.covers (y.seg.around p q)) :
    Sized x.seg (gain lam k) (12288*(gain lam k)^3)
      (fun a => Rect.linear (gain lam k) (profile us y.seg (x.row m) (x.col m) a) p q) :=
  Rect.linear_bound (f := profile us y.seg (x.row m) (x.col m))
    (gain_one (by linarith) k) (h.profile_all hl hy hi)

theorem Stock.quadratic (h : Stock lam k us) (hl : 64 ≤ lam)
    (hy : y.Beneath x) (hi : x.seg.covers (y.seg.around p q)) :
    Sized x.seg (gain lam k) (12288*(gain lam k)^3)
      (fun a => Rect.quadratic (gain lam k) (profile us y.seg (x.row m) (x.col m) a) p q) :=
  Rect.quadratic_bound (f := profile us y.seg (x.row m) (x.col m))
    (gain_one (by linarith) k) (h.profile_all hl hy hi)

end Atom

end XXZ
