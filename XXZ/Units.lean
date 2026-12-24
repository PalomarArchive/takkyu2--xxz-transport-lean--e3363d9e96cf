module

public import XXZ.Promotion
public import XXZ.Norms

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical Matrix.Norms.L2Operator

namespace Span

def envelope (I J : Span) : Span :=
  ⟨min I.left J.left,max I.right J.right,
    (min_le_left _ _).trans_lt (I.proper.trans_le (le_max_left _ _))⟩

def touches (I J : Span) := ∃ i ∈ I.points, i ∈ J.points

variable {I J : Span} {i m : ℕ}

theorem touches.symm (h : I.touches J) : J.touches I := by
  obtain ⟨i,hi,hj⟩ := h
  exact ⟨i,hj,hi⟩

theorem env_left (I J : Span) : (I.envelope J).covers I := ⟨min_le_left _ _,le_max_left _ _⟩
theorem env_right (I J : Span) : (I.envelope J).covers J := ⟨min_le_right _ _,le_max_right _ _⟩

theorem covers.env {K : Span} (hi : K.covers I) (hj : K.covers J) :
    K.covers (I.envelope J) := ⟨le_min hi.1 hj.1,max_le hi.2 hj.2⟩

theorem env_comm (I J : Span) : I.envelope J = J.envelope I :=
  Span.ext (min_comm _ _) (max_comm _ _)

theorem touches.points (h : I.touches J) :
    (I.envelope J).points = I.points ∪ J.points := by
  obtain ⟨j,hj,hk⟩ := h
  simp only [mem_points] at hj hk
  ext i
  simp only [mem_union,mem_points,envelope]
  omega

theorem touches.bonds (h : I.touches J) :
    (I.envelope J).bonds = I.bonds ∪ J.bonds := by
  obtain ⟨j,hj,hk⟩ := h
  simp only [mem_points] at hj hk
  ext i
  simp only [mem_union,mem_bonds,envelope]
  omega

theorem touches.width (h : I.touches J) :
    (I.envelope J).width ≤ I.width+J.width := by
  rw [← card_bonds,h.bonds,← I.card_bonds,← J.card_bonds]
  exact card_union_le _ _

theorem in_box (h : I.right < m) (hi : i ∈ I.points) : i < m :=
  lt_of_le_of_lt (mem_points.mp hi).2 h

end Span

namespace Tile

variable {m : ℕ} {x y : Tile} {s t u : Config m}

def row (x : Tile) (m : ℕ) : Config m := fun i => (x.bits i.val).1
def col (x : Tile) (m : ℕ) : Config m := fun i => (x.bits i.val).2

/-- Matrix unit on a finite site support, tensored with the identity outside. -/
structure Acts (x : Tile) (s t : Config m) : Prop where
  on : ∀ i : Fin m, i.val ∈ x.seg.points → x.bits i.val = (s i,t i)
  off : ∀ i : Fin m, i.val ∉ x.seg.points → s i = t i

def mat (x : Tile) (m : ℕ) : Op m := Matrix.of fun s t => if x.Acts s t then 1 else 0

theorem canonical (x : Tile) (m : ℕ) : x.Acts (x.row m) (x.col m) :=
  ⟨fun _ _ => rfl,fun i hi => by simp [row,col,x.clear _ hi]⟩

theorem Acts.rev (h : x.Acts s t) : x.rev.Acts t s :=
  ⟨fun i hi => congrArg Prod.swap (h.on i hi),fun i hi => (h.off i hi).symm⟩

theorem Acts.unique (h : x.Acts s t) (g : x.Acts s u) : t = u := by
  funext i
  by_cases hi : i.val ∈ x.seg.points
  · exact congrArg Prod.snd ((h.on i hi).symm.trans (g.on i hi))
  exact (h.off i hi).symm.trans (g.off i hi)

theorem Acts.flip (h : x.Acts s t) (i : Fin m) : x.flip i.val ↔ s i ≠ t i := by
  by_cases hi : i.val ∈ x.seg.points
  · simp [Tile.flip,h.on i hi]
  simp [Tile.flip,x.clear _ hi,h.off i hi]

theorem Acts.eq (h : x.Acts s t) (hd : x.diagonal) : s = t :=
  funext fun i => not_not.mp (mt (h.flip i).mpr (hd _))

theorem Acts.diag (h : x.Acts s s) (hm : x.fits m) : x.diagonal := by
  intro i hi
  exact (h.flip ⟨i,Span.in_box hm (flip_mem hi)⟩).mp hi rfl

theorem mat_apply (x : Tile) (s t : Config m) :
    x.mat m s t = if x.Acts s t then 1 else 0 := rfl

theorem Acts.entry (h : x.Acts s t) : x.mat m s t = 1 := ite_eq_left h

theorem mat_ne : x.mat m s t ≠ 0 ↔ x.Acts s t := by simp [mat_apply]

theorem mat_zero (h : ¬ x.Acts s t) : x.mat m s t = 0 := ite_eq_right h

theorem mat_transpose (x : Tile) (m : ℕ) : (x.mat m)ᵀ = x.rev.mat m := by
  ext s t
  have he : x.Acts t s ↔ x.rev.Acts s t := ⟨Acts.rev,fun h => by simpa using h.rev⟩
  simp only [transpose_apply,mat_apply,he]

theorem mat_local (x : Tile) (m : ℕ) : Local (↑x.seg.points : Set ℕ) (x.mat m) := by
  refine ⟨fun _ _ he => (mat_ne.mp he).off,?_⟩
  intro z hz s t
  have he : x.Acts (flipSites z s) (flipSites z t) ↔ x.Acts s t := by
    constructor
    · intro h
      refine ⟨fun i hi => by simpa [hz i hi] using h.on i hi,fun i hi => ?_⟩
      simpa using h.off i hi
    intro h
    exact ⟨fun i hi => by simpa [hz i hi] using h.on i hi,
      fun i hi => by simp [h.off i hi]⟩
  simp only [mat_apply,he]

theorem mat_comm (h : ¬ x.seg.touches y.seg) (m : ℕ) :
    Commute (x.mat m) (y.mat m) :=
  (x.mat_local m).commute (y.mat_local m) (Set.disjoint_left.mpr fun i hi hj => h ⟨i,hi,hj⟩)

theorem mat_diagonal (hd : x.diagonal) (m : ℕ) :
    x.mat m = Matrix.diagonal fun s => x.mat m s s := by
  ext s t
  by_cases he : s = t
  · subst t; simp
  rw [Matrix.diagonal_apply_ne _ he]
  exact mat_zero fun h => he (h.eq hd)

theorem product_entry (x y : Tile) (s t : Config m) :
    (x.mat m * y.mat m) s t = if ∃ u, x.Acts s u ∧ y.Acts u t then 1 else 0 := by
  rw [Matrix.mul_apply]
  split
  · rename_i h
    obtain ⟨u,h₁,h₂⟩ := h
    rw [sum_eq_single_of_mem u (mem_univ _) (fun v _ hn =>
      by rw [mat_zero (show ¬ x.Acts s v from fun hv => hn (hv.unique h₁)),zero_mul]),
      h₁.entry,h₂.entry,one_mul]
  rename_i h
  apply sum_eq_zero
  intro u _
  by_contra hn
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
  exact h ⟨u,mat_ne.mp hx,mat_ne.mp hy⟩

theorem mat_norm (x : Tile) (m : ℕ) : ‖x.mat m‖ ≤ 1 := by
  have he : (x.mat m)ᵀ * x.mat m =
      Matrix.diagonal (fun t => if ∃ s, x.Acts s t then (1:ℝ) else 0) := by
    rw [mat_transpose]
    ext s t
    rw [product_entry,Matrix.diagonal_apply]
    by_cases e : s = t
    · subst t
      rw [ite_eq_left rfl]
      have h : (∃ u, x.rev.Acts s u ∧ x.Acts u s) ↔ ∃ u, x.Acts u s :=
        ⟨fun ⟨u,_,h⟩ => ⟨u,h⟩,fun ⟨u,h⟩ => ⟨u,h.rev,h⟩⟩
      simp only [h]
    rw [ite_eq_right e,ite_eq_right]
    rintro ⟨u,ha,hb⟩
    have hc : x.Acts u s := by simpa using ha.rev
    exact e (hc.unique hb)
  have h := l2_opNorm_conjTranspose_mul_self (x.mat m)
  rw [conjTranspose_eq_transpose_of_trivial,he] at h
  have h' : ‖x.mat m‖ * ‖x.mat m‖ ≤ 1 := by
    rw [← h]
    apply diag_le zero_le_one
    intro i
    split <;> norm_num
  nlinarith

end Tile

end XXZ
