module

public import XXZ.Contacts

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

theorem wave_pos (k : ℕ) : 0 < wave k := zero_lt_one.trans_le (wave_one k)

theorem reserve_le (k : ℕ) : reserve k ≤ 5 := div_le_self (by norm_num) (wave_one _)

theorem radius_cost (k : ℕ) :
    ((2^(2*radius k):ℕ):ℝ) * exp (2*reserve k*radius k) * (2*radius k+1:ℝ) ≤ exp (wave k) := by
  let r := radius k
  have h₂ : ((2^(2*r):ℕ):ℝ) ≤ exp (2*r:ℝ) := by
    push_cast
    have he : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
    apply (pow_le_pow_left₀ (by norm_num) he (2*r)).trans
    rw [← exp_nat_mul]
    push_cast
    simp
  have h₃ := add_one_le_exp (2*r:ℝ)
  apply le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le) h₃ (by positivity) (by positivity))
  rw [← exp_add,← exp_add]
  apply exp_le_exp.mpr
  unfold r
  linarith [radius_upper k,mul_le_mul_of_nonneg_right (reserve_le k)
    (Nat.cast_nonneg (α := ℝ) (radius k)),Nat.cast_nonneg (α := ℝ) (radius k)]

theorem collect_uniform {α : Type*} {xs : List α} {f : α → ℝ} {b : ℝ}
    (h : ∀ a ∈ xs, f a ≤ b) : collect xs f ≤ xs.length*b := by
  apply (collect_le h).trans
  rw [collect,List.map_const',List.sum_replicate,nsmul_eq_mul]

namespace Atom

variable {m k : ℕ} {u : Atom m} {us ds : List (Atom m)} {lam r A : ℝ}

def neighborhoodSum (lam s : ℝ) (i r : ℕ) (u : Atom m) :=
  ∑ j ∈ Icc (i-r) (i+r), point lam s j u

theorem neighborhood_nonneg (lam s : ℝ) (i r : ℕ) (u : Atom m) :
    0 ≤ neighborhoodSum lam s i r u := sum_nonneg fun _ _ => point_nonneg _ _ _ _

theorem nearby {i : ℕ} (hi : i ∈ (u.tile.seg.padded m k).points) (lam s : ℝ) :
    weigh lam s u ≤ neighborhoodSum lam s i k u := by
  let I := u.tile.seg
  let j := max I.left (min i I.right)
  have hp := I.proper
  change i ∈ (I.padded m k).points at hi
  simp only [Span.mem_points,Span.padded,Span.around] at hi
  have he : j ∈ I.points := by rw [Span.mem_points]; unfold j; omega
  have hb : j ∈ Icc (i-k) (i+k) := by rw [mem_Icc]; unfold j; omega
  exact (point_here he lam s).symm.trans_le
    (single_le_sum (f := fun j => point lam s j u) (fun _ _ => point_nonneg _ _ _ _) hb)

theorem padded_point (lam : ℝ) (hr : 0 ≤ r) (i : ℕ) (u : Atom m) {y : Tile}
    (he : y.seg = u.tile.seg.padded m k) :
    point lam r i (u.seed y) ≤ exp (2*r*k)*neighborhoodSum lam r i k u := by
  by_cases hi : i ∈ y.seg.points
  · rw [point_here (u := u.seed y) hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (nearby (u := u) (k := k) (he ▸ hi) lam r) (exp_pos _).le)
    change exp (lam*u.fund + r*y.seg.width) * u.bound ≤
      exp (2*r*k)*(exp (lam*u.fund + r*u.tile.seg.width)*u.bound)
    rw [← mul_assoc,← exp_add]
    refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) u.nonneg
    have hw : (y.seg.width:ℝ) ≤ u.tile.seg.width+2*(k:ℝ) := by
      rw [he]; exact_mod_cast u.tile.seg.padded_width m k
    linarith only [mul_le_mul_of_nonneg_left hw hr]
  rw [point_away (u := u.seed y) hi]
  exact mul_nonneg (exp_pos _).le (neighborhood_nonneg _ _ _ _ _)

theorem pad_size (k : ℕ) (u : Atom m) : (padList k u).length ≤ 2^(2*radius k) := by
  rw [padList,List.length_map,Finset.length_toList]
  exact (Tile.ext_card (u.tile.seg.padded_covers _ _)).trans
    (Nat.pow_le_pow_right (by norm_num) (by
      have := u.tile.seg.padded_width m (radius k)
      omega))

theorem pad_sum (lam : ℝ) (k i : ℕ) (u : Atom m) :
    collect (padList k u) (point lam (reserve k) i) ≤
    (((2^(2*radius k):ℕ):ℝ) * exp (2*reserve k*radius k)) *
      neighborhoodSum lam (reserve k) i (radius k) u := by
  rw [mul_assoc]
  refine (collect_uniform (b := exp (2*reserve k*radius k) *
    neighborhoodSum lam (reserve k) i (radius k) u) ?_).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (pad_size k u))
      (mul_nonneg (exp_pos _).le (neighborhood_nonneg _ _ _ _ _)))
  intro v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  have he := (Tile.ext_info (u.tile.seg.padded_covers m (radius k))
    (Finset.mem_toList.mp hy)).1
  exact padded_point _ (reserve_pos k).le _ _ he

theorem Small.neighborhood (h : Small lam r A us) (i k : ℕ) :
    collect us (neighborhoodSum lam r i k) ≤ (2*k+1:ℝ)*A := by
  unfold neighborhoodSum
  rw [collect_sum]
  apply (sum_le_sum (fun j _ => h j)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  apply mul_le_mul_of_nonneg_right _ h.nonneg
  exact_mod_cast (show i+k+1-(i-k) ≤ 2*k+1 by omega)

theorem Small.expanded (h : Small lam (reserve k) A us) :
    Small lam (reserve k) (exp (wave k)*A) (Atom.expanded k us) := by
  intro i
  rw [Atom.expanded,collect_flat]
  apply (collect_le (fun u _ => pad_sum lam k i u)).trans
  rw [mul_collect]
  apply le_trans (mul_le_mul_of_nonneg_left (h.neighborhood i (radius k)) (by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (radius_cost k) h.nonneg

theorem boost_point (u : Atom m) (f : Scalar m) (b : ℝ) (hb : 0 ≤ b) (lam r : ℝ) (i : ℕ) :
    point lam r i (u.boost f b hb) = (2*b)*point lam r i u := by
  have he : weigh lam r (u.boost f b hb) = (2*b)*weigh lam r u := by
    simp only [weigh,boost]
    ring
  rw [point,point,he,mul_ite,mul_zero]
  rfl

theorem Small.bright (h : Small lam r A us) (k : ℕ) (ds : List (Atom m)) :
    Small lam r (4*A) (us.map (Atom.bright lam k ds)) := by
  refine h.map_le _ (by norm_num) fun i u => ?_
  rw [Atom.bright,boost_point]
  exact le_of_eq (by norm_num)

theorem Small.dark (h : Small lam r A us) (k : ℕ) (ds : List (Atom m)) :
    Small lam r (4*A) (us.map (Atom.dark lam k ds)) := by
  refine h.map_le _ (by norm_num) fun i u => ?_
  rw [Atom.dark,boost_point]
  exact le_of_eq (by norm_num)

end Atom

end XXZ
