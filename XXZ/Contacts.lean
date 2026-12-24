module

public import XXZ.PointSums

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Classical

namespace Atom

variable {m i : ℕ} {lam r s δ A B C : ℝ} {us vs : List (Atom m)} {u v z : Atom m}

/-- Charges weight to `u` whenever the observed site lies in `u` and `v` meets its support. -/
def contact (lam r : ℝ) (i : ℕ) (u v : Atom m) :=
  point lam r i u * ∑ j ∈ u.tile.seg.points, point lam r j v

def contacts (lam r : ℝ) (i : ℕ) (u v : Atom m) :=
  contact lam r i u v + contact lam r i v u

theorem contact_nonneg (lam r : ℝ) (i : ℕ) (u v : Atom m) :
    0 ≤ contact lam r i u v := mul_nonneg (point_nonneg _ _ _ _)
  (sum_nonneg fun _ _ => point_nonneg _ _ _ _)

theorem contacts_nonneg (lam r : ℝ) (i : ℕ) (u v : Atom m) : 0 ≤ contacts lam r i u v :=
  add_nonneg (contact_nonneg _ _ _ _ _) (contact_nonneg _ _ _ _ _)

theorem touches_le (ht : u.tile.seg.touches v.tile.seg) (lam r : ℝ) :
    weigh lam r v ≤ ∑ j ∈ u.tile.seg.points, point lam r j v := by
  obtain ⟨j,hj,hv⟩ := ht
  exact (point_here hv lam r).symm.trans_le
    (single_le_sum (f := fun j => point lam r j v) (fun _ _ => point_nonneg _ _ _ _) hj)

theorem contact_le (ht : u.tile.seg.touches v.tile.seg) (hi : i ∈ u.tile.seg.points)
    (lam r : ℝ) : weigh lam r u * weigh lam r v ≤ contact lam r i u v := by
  rw [contact,point_here hi]
  exact mul_le_mul_of_nonneg_left (touches_le ht _ _) (weigh_nonneg _ _ _)

theorem contacts_le (ht : u.tile.seg.touches v.tile.seg)
    (hi : i ∈ (u.tile.seg.envelope v.tile.seg).points) (lam r : ℝ) :
    weigh lam r u * weigh lam r v ≤ contacts lam r i u v := by
  rw [ht.points,mem_union] at hi
  rcases hi with hi|hi
  · exact (contact_le ht hi _ _).trans (le_add_of_nonneg_right (contact_nonneg _ _ _ _ _))
  rw [mul_comm]
  exact (contact_le ht.symm hi _ _).trans (le_add_of_nonneg_left (contact_nonneg _ _ _ _ _))

theorem Small.contacts_sum (hu : Small lam s A us) (hv : Small lam s B vs)
    (hd : 0 < δ) (hs : r+δ ≤ s) (i : ℕ) :
    collect us (fun u => collect vs (contact lam r i u)) ≤ (1+δ⁻¹)*A*B := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (hu.width hd hs i) hv.nonneg)
  rw [← collect_mul]
  apply collect_le
  intro u _
  unfold contact
  rw [mul_collect,collect_sum]
  have hh := hv.lower (show r ≤ s by linarith)
  have he : ∑ j ∈ u.tile.seg.points, collect vs (point lam r j) ≤
      (u.tile.seg.width+1:ℝ)*B := by
    apply (sum_le_sum (fun j _ => hh j)).trans
    rw [sum_const,nsmul_eq_mul,Span.card_points,Nat.cast_succ]
  exact (mul_le_mul_of_nonneg_left he (point_nonneg _ _ _ _)).trans_eq (by ring)

theorem Small.combine (hu : Small lam s A us) (hv : Small lam s B vs)
    (hd : 0 < δ) (hs : r+δ ≤ s) (hc : 0 ≤ C)
    (f : Atom m → Atom m → List (Atom m))
    (hf : ∀ i u v, collect (f u v) (point lam r i) ≤ C*contacts lam r i u v) :
    Small lam r (2*C*(1+δ⁻¹)*A*B) (us.flatMap (fun u => vs.flatMap (f u))) := by
  intro i
  simp only [collect_flat]
  refine le_trans (collect_le (fun u _ => collect_le (fun v _ => hf i u v))) ?_
  have he (u : Atom m) :
      collect vs (fun v => C*contacts lam r i u v) =
      C*(collect vs (contact lam r i u)+collect vs (fun v => contact lam r i v u)) := by
    unfold contacts
    rw [mul_collect,collect_add]
  simp only [he,mul_collect,collect_add]
  rw [collect_swap us vs (fun u v => contact lam r i v u)]
  exact (mul_le_mul_of_nonneg_left (add_le_add (hu.contacts_sum hv hd hs i)
    (hv.contacts_sum hu hd hs i)) hc).trans_eq (by ring)

theorem envelope_weight (hr : 0 ≤ r) (hc : 0 ≤ C) (ht : u.tile.seg.touches v.tile.seg)
    (he : z.tile.seg = u.tile.seg.envelope v.tile.seg)
    (hf : z.fund = u.fund+v.fund) (hb : z.bound ≤ C*u.bound*v.bound) (i : ℕ) :
    point lam r i z ≤ C*contacts lam r i u v := by
  by_cases hi : i ∈ z.tile.seg.points
  · rw [point_here hi]
    apply le_trans _ (mul_le_mul_of_nonneg_left (contacts_le ht (he ▸ hi) lam r) hc)
    unfold weigh
    have hw : (z.tile.seg.width:ℝ) ≤ u.tile.seg.width + (v.tile.seg.width:ℝ) := by
      rw [he]
      exact_mod_cast ht.width
    have hp := exp_le_exp.mpr (show lam*z.fund+r*z.tile.seg.width ≤
      lam*u.fund+r*u.tile.seg.width+(lam*v.fund+r*v.tile.seg.width) by
        rw [hf]; linarith only [mul_le_mul_of_nonneg_left hw hr])
    rw [exp_add (_+_) (_+_)] at hp
    exact (mul_le_mul hp hb z.nonneg (by positivity)).trans_eq (by ring)
  rw [point_away hi]
  exact mul_nonneg hc (contacts_nonneg _ _ _ _ _)

theorem ordered_weight (hr : 0 ≤ r) (ht : u.tile.seg.touches v.tile.seg) {c : ℝ} (hc : |c| = 1)
    (lam : ℝ) (i : ℕ) :
    collect (orderedTerms c u v) (point lam r i) ≤ 2*contacts lam r i u v := by
  rw [orderedTerms]
  split
  · rw [collect_cons,collect_nil,add_zero,scaleBy_point,hc,one_mul]
    exact envelope_weight hr (by norm_num) ht rfl rfl le_rfl _
  rw [collect_nil]
  exact mul_nonneg (by norm_num) (contacts_nonneg _ _ _ _ _)

theorem bracket_weight (hr : 0 ≤ r) (lam : ℝ) (i : ℕ) (u v : Atom m) :
    collect (bracket u v) (point lam r i) ≤ 4*contacts lam r i u v := by
  rw [bracket]
  split
  · rename_i ht
    rw [collect_append]
    have h₁ := ordered_weight hr ht abs_one lam i
    have h₂ := ordered_weight hr ht.symm (c := -1) (by norm_num) lam i
    rw [contacts,add_comm] at h₂
    unfold contacts at h₁ ⊢
    linarith
  exact mul_nonneg (by norm_num) (contacts_nonneg _ _ _ _ _)

theorem Small.brackets (hu : Small lam s A us) (hv : Small lam s B vs) (hr : 0 ≤ r)
    (hd : 0 < δ) (hs : r+δ ≤ s) :
    Small lam r (8*(1+δ⁻¹)*A*B) (Atom.brackets us vs) := by
  rw [show (8:ℝ)=2*4 by norm_num]
  exact hu.combine hv hd hs (by norm_num) bracket (bracket_weight hr _)

def dressed (us vs : List (Atom m)) :=
  us.flatMap fun u => vs.flatMap fun v => if u.live v then [u.dress v] else []

theorem Small.dressed (hu : Small lam s A us) (hv : Small lam s B vs) (hr : 0 ≤ r)
    (hd : 0 < δ) (hs : r+δ ≤ s) :
    Small lam r (4*(1+δ⁻¹)*A*B) (Atom.dressed us vs) := by
  rw [show (4:ℝ)=2*2 by norm_num]
  refine hu.combine hv hd hs (by norm_num)
    (fun u v => if u.live v then [u.dress v] else []) ?_
  intro i u v
  split
  · rename_i he
    rw [collect_cons,collect_nil,add_zero]
    exact envelope_weight hr (by norm_num) he.touches rfl rfl le_rfl _
  exact mul_nonneg (by norm_num) (contacts_nonneg _ _ _ _ _)

end Atom

end XXZ
