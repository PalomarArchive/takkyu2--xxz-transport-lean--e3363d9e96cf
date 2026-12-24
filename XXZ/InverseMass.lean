module

public import XXZ.PaddedMass

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

namespace Atom

variable {m : ℕ} {lam s d A B C : ℝ} {us ds : List (Atom m)}

def extra (u v : Atom m) := if u.live v then [u.dress v] else []

def factor (d : ℝ) := 24576 * |d|^3

theorem factor_nonneg (d : ℝ) : 0 ≤ factor d := by unfold factor; positivity

theorem decorate_point (u : Atom m) (f : Scalar m) (d lam s : ℝ) (i : ℕ) :
    point lam s i (u.decorate d f) = factor d * point lam s i u := by
  rw [decorate,boost_point,factor]
  ring

theorem edgeTerms_point (d : ℝ) (ds : List (Atom m)) (u v : Atom m) (lam s : ℝ) (i : ℕ) :
    collect (edgeTerms d ds u v) (point lam s i) =
      factor d * collect (extra u v) (point lam s i) := by
  rw [edgeTerms,extra]
  split
  · simp only [fringe,collect_cons,collect_nil,add_zero,decorate_point]
  simp

theorem cornerTerms_point (d : ℝ) (ds : List (Atom m)) (u v w : Atom m)
    (lam s : ℝ) (i : ℕ) :
    collect (cornerTerms d ds u v w) (point lam s i) ≤
      factor d * collect (extra u v) (fun z => collect (extra z w) (point lam s i)) := by
  rw [cornerTerms]
  split
  · rename_i he
    simp only [extra,ite_eq_left he.2.1,ite_eq_left he.2.2,corner,decorate_point,collect_cons,collect_nil,add_zero,le_refl]
  exact mul_nonneg (factor_nonneg _)
    (collect_nonneg fun _ _ => collect_nonneg fun _ _ => point_nonneg _ _ _ _)

theorem dressed_collect (us ds : List (Atom m)) (f : Atom m → ℝ) :
    collect (Atom.dressed us ds) f =
      collect us (fun u => collect ds (fun v => collect (extra u v) f)) := by
  simp only [dressed,extra,collect_flat]

theorem one_corners (d : ℝ) (ds : List (Atom m)) (u v : Atom m)
    (lam s : ℝ) (i : ℕ) :
    collect ds (fun w => collect (cornerTerms d ds u v w) (point lam s i)) ≤
      factor d * collect (extra u v)
        (fun z => collect ds (fun w => collect (extra z w) (point lam s i))) := by
  apply (collect_le fun w _ => cornerTerms_point d ds u v w lam s i).trans
  rw [mul_collect,collect_swap ds (extra u v) (fun w z => collect (extra z w) (point lam s i))]

theorem inverse_point (d : ℝ) (ds : List (Atom m)) (u : Atom m)
    (lam s : ℝ) (i : ℕ) :
    collect (inverseTerms d ds u) (point lam s i) ≤ factor d *
      (point lam s i u +
        collect ds (fun v => collect (extra u v) (point lam s i)) +
        collect ds (fun v => collect (extra u v)
          (fun z => collect ds (fun w => collect (extra z w) (point lam s i))))) := by
  rw [inverseTerms,collect_cons,collect_append,core,decorate_point,collect_flat,collect_flat]
  simp only [collect_flat,edgeTerms_point,mul_collect]
  rw [← add_assoc,mul_add,mul_add]
  apply add_le_add_right
  rw [← mul_collect]
  exact collect_le fun v _ => one_corners _ _ _ _ _ _ _

theorem Small.inverse (h : Small lam s A us) (h₁ : Small lam s B (Atom.dressed us ds))
    (h₂ : Small lam s C (Atom.dressed (Atom.dressed us ds) ds)) (d : ℝ) :
    Small lam s (factor d*(A+B+C)) (us.flatMap (inverseTerms d ds)) := by
  intro i
  rw [collect_flat]
  apply (collect_le fun u _ => inverse_point d ds u lam s i).trans
  rw [mul_collect,collect_add,collect_add]
  have hb := h₁ i
  have hc := h₂ i
  rw [dressed_collect] at hb
  rw [dressed_collect,dressed_collect] at hc
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (h i) hb) hc) (factor_nonneg d)

end Atom

end XXZ
