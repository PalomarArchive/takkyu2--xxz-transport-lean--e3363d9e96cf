module

public import XXZ.Sources

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

namespace Atom

variable {m k t q : ℕ} {lam : ℝ} {O : Oracle m} {u v w : Atom m}
    {ds : List (Atom m)}

def decorate (u : Atom m) (d : ℝ) (f : Scalar m) : Atom m :=
  u.boost f (12288 * |d|^3) (by positivity)

def core (d : ℝ) (ds : List (Atom m)) (u : Atom m) : Atom m :=
  u.decorate d (fun a => safeInv d (testGap ds u.tile a))

def fringe (d : ℝ) (ds : List (Atom m)) (u v : Atom m) : Atom m :=
  let z := u.dress v
  let S := grid ds u.tile.seg
  z.decorate d fun a =>
    Rect.linear d (profile ds u.tile.seg (z.tile.row m) (z.tile.col m) a) (S.p v) (S.q v)

def corner (d : ℝ) (ds : List (Atom m)) (u v w : Atom m) : Atom m :=
  let z := (u.dress v).dress w
  let S := grid ds u.tile.seg
  z.decorate d fun a =>
    Rect.quadratic d (profile ds u.tile.seg (z.tile.row m) (z.tile.col m) a) (S.p v) (S.q w)

def edgeTerms (d : ℝ) (ds : List (Atom m)) (u v : Atom m) :=
  if u.live v then [fringe d ds u v] else []

def cornerTerms (d : ℝ) (ds : List (Atom m)) (u v w : Atom m) :=
  if (grid ds u.tile.seg).cross v w ∧ u.live v ∧ (u.dress v).live w then [corner d ds u v w]
    else []

/-- Expands a padded off-diagonal input into at most one central term, one
correction per existing diagonal term, and one term per ordered pair. -/
def inverseTerms (d : ℝ) (ds : List (Atom m)) (u : Atom m) :=
  core d ds u :: (ds.flatMap (edgeTerms d ds u) ++
    ds.flatMap (fun v => ds.flatMap (cornerTerms d ds u v)))

theorem single_hull (ds : List (Atom m)) (u v : Atom m) :
    u.tile.seg.around ((grid ds u.tile.seg).p v) ((grid ds u.tile.seg).q v) =
      (u.dress v).tile.seg :=
  Span.around_hull _ _

theorem pair_hull (h : (grid ds u.tile.seg).cross v w) :
    u.tile.seg.around ((grid ds u.tile.seg).p v) ((grid ds u.tile.seg).q w) =
      ((u.dress v).dress w).tile.seg :=
  Span.around_pair (I := u.tile.seg) (J := v.tile.seg) (K := w.tile.seg) h.1 h.2

theorem beneath_dress (u v : Atom m) : u.tile.Beneath (u.dress v).tile :=
  Tile.beneath_attach _ _

theorem Source.core (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam) :
    (Atom.core (gain lam k) ds u).Source lam k O t q := by
  have hp := (gain_pos lam k).le
  have hd := gain_one (show 0 ≤ lam by linarith) k
  have hb : 4*2*gain lam k ≤ 12288*(gain lam k)^3 := by
    have ht := (Rect.poly_bound hd).1
    nlinarith [mul_le_mul_of_nonneg_right hd hp]
  unfold Atom.core decorate
  simp only [abs_of_nonneg hp]
  exact hu.boost (((hs.test hl u.tile).inv hp (by norm_num)).mono hp hb) _

theorem Source.fringe (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hv : v ∈ ds) (hc : v.Accurate lam O) (hd : v.tile.diagonal) (he : u.live v) :
    (Atom.fringe (gain lam k) ds u v).Source lam k O t (q+1) := by
  have ha := hu.dress (hs.valid _ hv) hc (by linarith) hd he
  simp only [Atom.fringe,decorate,abs_of_pos (gain_pos lam k)]
  exact ha.boost (hs.linear hl (beneath_dress u v)
    (by rw [single_hull]; exact .refl _)) _

theorem Source.corner (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hv : v ∈ ds) (hw : w ∈ ds) (hc : ∀ z ∈ ds, z.Accurate lam O)
    (hd : ∀ z ∈ ds, z.tile.diagonal)
    (hp : (grid ds u.tile.seg).cross v w) (he : u.live v) (hf : (u.dress v).live w) :
    (Atom.corner (gain lam k) ds u v w).Source lam k O t (q+2) := by
  have ha := hu.dress (hs.valid _ hv) (hc _ hv) (by linarith) (hd _ hv) he
  have hb := ha.dress (hs.valid _ hw) (hc _ hw) (by linarith) (hd _ hw) hf
  simp only [Atom.corner,decorate,abs_of_pos (gain_pos lam k)]
  exact hb.boost (hs.quadratic hl ((beneath_dress u v).trans (beneath_dress _ w))
    (by rw [pair_hull hp]; exact .refl _)) _

theorem Source.inverse (hu : u.Source lam k O t q) (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hc : ∀ z ∈ ds, z.Accurate lam O) (hd : ∀ z ∈ ds, z.tile.diagonal) :
    ∀ z ∈ inverseTerms (gain lam k) ds u, z.Source lam k O t (q+2) := by
  intro z hz
  rw [inverseTerms,List.mem_cons,List.mem_append] at hz
  rcases hz with rfl|hz|hz
  · exact (hu.core hs hl).mono (by omega)
  · obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
    rw [edgeTerms] at hz
    split at hz
    · rename_i he
      obtain rfl := List.mem_singleton.mp hz
      exact (hu.fringe hs hl hv (hc _ hv) (hd _ hv) he).mono (by omega)
    cases hz
  obtain ⟨v,hv,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨w,hw,hz⟩ := List.mem_flatMap.mp hz
  rw [cornerTerms] at hz
  split at hz
  · rename_i he
    obtain rfl := List.mem_singleton.mp hz
    exact hu.corner hs hl hv hw hc hd he.1 he.2.1 he.2.2
  cases hz

end Atom

end XXZ
