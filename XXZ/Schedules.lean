module

public import XXZ.FarTerms

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

variable {m k : ℕ} {lam : ℝ} {us : List (Atom m)} {y : Tile}

/-- Unused records can test a single coordinate. In a fitted interval the
dummy pivot is chosen inside it. -/
def fallback (hm : 0 < m) (y : Tile) : Fin m :=
  ⟨min y.seg.left (m-1),by omega⟩

theorem fallback_mem (hm : 0 < m) (hy : y.fits m) :
    (fallback hm y).val ∈ y.seg.points := by
  have := y.seg.proper
  unfold Tile.fits at hy
  rw [Span.mem_points]
  unfold fallback
  simp only
  omega

def coordinate (m : ℕ) (i : Fin m) (k : ℕ) : Mark m where
  support := {i}
  pivot := i
  weight := wave k
  weight_one := wave_one _
  gap x := x i
  meas := measurable_pi_apply _
  uses x y h := h i (mem_singleton_self _)
  slope x u v := by simp; linarith [abs_nonneg (u-v)]

theorem coordinate_support (hm : 0 < m) (hy : y.fits m) (k : ℕ) :
    (coordinate m (fallback hm y) k).support ⊆ sites m y.seg.left (y.seg.right+1) := by
  obtain ⟨hl,hr⟩ := Span.mem_points.mp (fallback_mem hm hy)
  exact singleton_subset_iff.mpr (mem_sites.mpr ⟨hl,Nat.lt_succ_of_le hr⟩)

def basicOracle (hm : 0 < m) : Oracle m where
  mark u := coordinate m (fallback hm u.2) u.1
  weight _ := rfl
  support u h := coordinate_support hm h u.1


namespace Atom.Stock

variable (h : Stock lam k us) (hl : 64 ≤ lam) (O : Oracle m)

theorem pivot_exists (hy : y.fits m) (hd : ¬ y.diagonal) : ∃ i : Fin m, y.flip i.val := by
  unfold Tile.diagonal at hd
  push Not at hd
  obtain ⟨i,hi⟩ := hd
  exact ⟨⟨i,Tile.fits_point hy (Tile.flip_mem hi)⟩,hi⟩

def activeMark (h : Stock lam k us) (hl : 64 ≤ lam) (y : Tile)
    (hy : y.fits m ∧ ¬y.diagonal) : Mark m where
  support := sites m y.seg.left (y.seg.right+1)
  pivot := (pivot_exists hy.1 hy.2).choose
  weight := wave k
  weight_one := wave_one _
  gap := testGap us y
  meas := (h.test hl y).meas
  uses a b he := (h.test hl y).based a b (fun i hi =>
    he i (mem_sites.mpr ⟨(Span.mem_points.mp hi).1,Nat.lt_succ_of_le (Span.mem_points.mp hi).2⟩))
  slope := h.steep hl (pivot_exists hy.1 hy.2).choose_spec

/-- Replaces only the current stage on field-valued functions before evaluating
at a disorder realization. -/
def install (h : Stock lam k us) (hl : 64 ≤ lam) (O : Oracle m) : Oracle m where
  mark u := if he : u.1 = k ∧ u.2.fits m ∧ ¬ u.2.diagonal then
      h.activeMark hl u.2 he.2 else O.mark u
  weight u := by
    split
    · rename_i he
      exact congrArg wave he.1.symm
    exact O.weight u
  support u hu := by
    split
    · exact Subset.rfl
    exact O.support u hu

theorem prior {u : Key} (hu : u.1 < k) :
    ((h.install hl O).mark u) = O.mark u := by
  simp only [install,dite_eq_right (show ¬(u.1 = k ∧ u.2.fits m ∧ ¬ u.2.diagonal)
    from fun he => hu.ne he.1)]

theorem keep_history {z : Stamp} (hr : z.rank ≤ k) (a : Fields m)
    (hh : Realized (O.fired lam a) z) : Realized ((h.install hl O).fired lam a) z :=
  hh.transfer (fun u hu he => by
    rw [Oracle.fired,h.prior hl O (hu.trans_le hr)]
    exact he)

theorem fired_iff (hy : y.fits m) (hd : ¬y.diagonal) (a : Fields m) :
    (h.install hl O).fired lam a (k,y) ↔ |testGap us y a| ≤ 2*fee lam k := by
  unfold Oracle.fired
  have he : (h.install hl O).mark (k,y) = h.activeMark hl y ⟨hy,hd⟩ := by
    unfold install
    dsimp only
    rw [dite_eq_left ⟨rfl,hy,hd⟩]
  rw [he]
  rfl

theorem slow_fires (hy : y.fits m) (hd : ¬y.diagonal) {a : Fields m}
    (hu : remain (gain lam k) (testGap us y a) ≠ 0) :
    (h.install hl O).fired lam a (k,y) ∧ (h.install hl O).fired lam a (k,y.rev) := by
  rw [h.fired_iff hl O hy hd,h.fired_iff hl O (y := y.rev) hy (mt Tile.diagonal_rev.mp hd)]
  exact testGap_symm hu

/-- The algebraic slow term meets both orientation tests on its support. -/
theorem slow_history {v : Stamp} (hv : v.rank = k) (hy : y.fits m)
    (he : v.tile.Beneath y) (hp : y.seg = v.tile.seg.padded m (radius k))
    (hd : ¬v.tile.diagonal) (a : Fields m)
    (hf : Realized (O.fired lam a) v)
    (hr : remain (gain lam k) (testGap us y a) ≠ 0) :
    Realized ((h.install hl O).fired lam a) (finish k 1 y v.fund) := by
  have hd' : ¬ y.diagonal := fun hh => hd fun _ h₁ => hh _ (he.flip_iff.mp h₁)
  obtain ⟨h₁,h₂⟩ := h.slow_fires hl O hy hd' hr
  have hf' := h.keep_history hl O hv.le a hf
  exact (Parents.start hf' hv he (by rw [hp]; exact Span.padded_bound _ _ _)).one he h₁ h₂

end Atom.Stock

end XXZ
