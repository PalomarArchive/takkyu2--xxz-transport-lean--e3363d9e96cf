module

public import XXZ.Units

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

namespace Tile

variable {m i : ℕ} {x y : Tile} {s t u : Config m}

theorem fits_point (h : x.fits m) (hi : i ∈ x.seg.points) : i < m := Span.in_box h hi

theorem flip_rev : x.rev.flip i ↔ x.flip i := ne_comm

theorem diagonal_rev : x.rev.diagonal ↔ x.diagonal := by simp [diagonal,flip_rev]

theorem Beneath.rev (h : x.Beneath y) : x.rev.Beneath y.rev :=
  ⟨h.1,fun i hi => congrArg Prod.swap (h.2.1 i hi),
    fun i hi => flip_rev.mpr (h.2.2 i (flip_rev.mp hi))⟩

theorem Beneath.flip_iff (h : x.Beneath y) : x.flip i ↔ y.flip i :=
  ⟨fun hi => by unfold flip; rw [h.2.1 _ (flip_mem hi)]; exact hi,h.2.2 i⟩

theorem Beneath.acts (h : x.Beneath y) (he : y.Acts s t) : x.Acts s t := by
  refine ⟨fun i hi => (h.2.1 _ hi).symm.trans (he.on i (h.1.points hi)),?_⟩
  intro i hi
  by_contra hn
  exact hi (flip_mem (h.2.2 i ((he.flip _).mpr hn)))

def Neutral (x : Tile) (m : ℕ) := Commute (x.mat m) (mag m)

theorem Neutral.rev (h : x.Neutral m) : x.rev.Neutral m := by
  have hh := congrArg Matrix.transpose h.eq.symm
  have he : (mag m)ᵀ = mag m := by rw [mag_diag,diagonal_transpose]
  rw [transpose_mul,transpose_mul,he,mat_transpose] at hh
  exact hh

theorem Beneath.neutral (h : x.Beneath y) (hx : x.Neutral m) : y.Neutral m := by
  have e := hx.eq
  rw [mag_diag] at e
  unfold Neutral
  change y.mat m * mag m = mag m * y.mat m
  rw [mag_diag]
  ext s t
  rw [mul_diagonal,diagonal_mul]
  by_cases he : y.Acts s t
  · have ha := congrArg (fun A : Op m => A s t) e
    simp only [mul_diagonal,diagonal_mul,(h.acts he).entry] at ha
    rw [he.entry]
    exact ha
  rw [mat_zero he,zero_mul,mul_zero]

def compatible (x y : Tile) : Prop :=
  ∀ i ∈ x.seg.points, i ∈ y.seg.points → (x.bits i).2 = (y.bits i).1

def glue (x y : Tile) : Tile where
  seg := x.seg.envelope y.seg
  bits i := (if i ∈ x.seg.points then (x.bits i).1 else (y.bits i).1,
             if i ∈ y.seg.points then (y.bits i).2 else (x.bits i).2)
  clear i hi := by
    have hx : i ∉ x.seg.points := fun hh => hi ((Span.env_left _ _).points hh)
    have hy : i ∉ y.seg.points := fun hh => hi ((Span.env_right _ _).points hh)
    simp [-Span.mem_points,hx,hy,x.clear _ hx,y.clear _ hy]

@[simp] theorem glue_seg (x y : Tile) : (x.glue y).seg = x.seg.envelope y.seg := rfl

theorem glue_fits (hx : x.fits m) (hy : y.fits m) : (x.glue y).fits m := max_lt hx hy

theorem glue_only_left (hx : i ∈ x.seg.points) (hy : i ∉ y.seg.points) :
    (x.glue y).bits i = x.bits i := by simp [-Span.mem_points,glue,hx,hy]

theorem glue_only_right (hx : i ∉ x.seg.points) (hy : i ∈ y.seg.points) :
    (x.glue y).bits i = y.bits i := by simp [-Span.mem_points,glue,hx,hy]

theorem compatible.left (h : x.compatible y) (hx : i ∈ x.seg.points) (hy : ¬y.flip i) :
    (x.glue y).bits i = x.bits i := by
  by_cases hb : i ∈ y.seg.points
  · have he := (h i hx hb).trans (not_not.mp hy)
    simp [-Span.mem_points,glue,hx,hb,← he]
  exact glue_only_left hx hb

theorem compatible.right (h : x.compatible y) (hx : ¬x.flip i) (hy : i ∈ y.seg.points) :
    (x.glue y).bits i = y.bits i := by
  by_cases hb : i ∈ x.seg.points
  · have he := (not_not.mp hx).trans (h i hb hy)
    simp [-Span.mem_points,glue,hb,hy,he]
  exact glue_only_right hb hy

theorem compatible.quiet (h : x.compatible y) (hx : ¬x.flip i) (hy : ¬y.flip i) :
    ¬ (x.glue y).flip i := by
  unfold flip
  by_cases hb : i ∈ x.seg.points
  · rw [h.left hb hy]
    exact hx
  by_cases hc : i ∈ y.seg.points
  · rw [h.right hx hc]
    exact hy
  simp [-Span.mem_points,glue,hb,hc,x.clear _ hb,y.clear _ hc]

theorem Acts.compatible (hx : x.Acts s u) (hy : y.Acts u t) (hm : x.fits m) :
    x.compatible y := by
  intro i hi hj
  have he := hx.on ⟨i,fits_point hm hi⟩ hi
  have hf := hy.on ⟨i,fits_point hm hi⟩ hj
  exact (congrArg Prod.snd he).trans (congrArg Prod.fst hf.symm)

theorem Acts.glue (hx : x.Acts s u) (hy : y.Acts u t) (h : x.seg.touches y.seg) :
    (x.glue y).Acts s t := by
  constructor
  · intro i hi
    rw [glue_seg,h.points,Finset.mem_union] at hi
    by_cases ha : i.val ∈ x.seg.points
    · by_cases hb : i.val ∈ y.seg.points
      · simp [-Span.mem_points,Tile.glue,ha,hb,hx.on i ha,hy.on i hb]
      rw [glue_only_left ha hb,hx.on i ha,hy.off i hb]
    have hb := hi.resolve_left ha
    rw [glue_only_right ha hb,hy.on i hb,hx.off i ha]
  intro i hi
  rw [glue_seg,h.points,Finset.mem_union,not_or] at hi
  exact (hx.off i hi.1).trans (hy.off i hi.2)

theorem compatible.split (h : x.compatible y) (he : (x.glue y).Acts s t) :
    ∃ u, x.Acts s u ∧ y.Acts u t := by
  let u : Config m := fun i => if i.val ∈ x.seg.points then (x.bits i.val).2 else s i
  refine ⟨u,⟨?_,?_⟩,?_,?_⟩
  · intro i hi
    have hu := he.on i ((Span.env_left _ _).points hi)
    have hz : (x.bits i.val).1 = s i := by simpa [-Span.mem_points,glue,hi] using congrArg Prod.fst hu
    simp [-Span.mem_points,u,hi,← hz]
  · intro i hi; simp [-Span.mem_points,u,hi]
  · intro i hi
    have hu := he.on i ((Span.env_right _ _).points hi)
    by_cases hb : i.val ∈ x.seg.points
    · have hz : (y.bits i.val).2 = t i := by simpa [-Span.mem_points,glue,hi] using congrArg Prod.snd hu
      simp [-Span.mem_points,u,hb,h _ hb hi,← hz]
    rw [glue_only_right hb hi] at hu
    simpa [-Span.mem_points,u,hb] using hu
  · intro i hi
    by_cases hb : i.val ∈ x.seg.points
    · have hu := he.on i ((Span.env_left _ _).points hb)
      rw [glue_only_left hb hi] at hu
      simp [-Span.mem_points,u,hb,hu]
    have ha : i.val ∉ (x.glue y).seg.points ∨ i.val ∈ (x.glue y).seg.points := (Classical.em _).symm
    rcases ha with ha|ha
    · simp [-Span.mem_points,u,hb,he.off i ha]
    have he' := he.on i ha
    simp [-Span.mem_points,glue,hb,hi,x.clear _ hb,y.clear _ hi] at he'
    simp [-Span.mem_points,u,hb,he'.1,he'.2]

theorem compatible.mat (h : x.compatible y) (ht : x.seg.touches y.seg) (m : ℕ) :
    x.mat m * y.mat m = (x.glue y).mat m := by
  ext s t
  have he : (∃ u, x.Acts s u ∧ y.Acts u t) ↔ (x.glue y).Acts s t :=
    ⟨fun ⟨u,hx,hy⟩ => hx.glue hy ht,h.split⟩
  rw [product_entry,mat_apply]
  split
  · rename_i h'
    exact (ite_eq_left (he.mp h')).symm
  rename_i h'
  exact (ite_eq_right (mt he.mpr h')).symm

theorem incompatible_mat (h : ¬ x.compatible y) (hm : x.fits m) :
    x.mat m * y.mat m = 0 := by
  ext s t
  rw [product_entry,Matrix.zero_apply,ite_eq_right]
  exact fun ⟨u,hx,hy⟩ => h (hx.compatible hy hm)

theorem compatible.neutral (h : x.compatible y) (ht : x.seg.touches y.seg)
    (hx : x.Neutral m) (hy : y.Neutral m) : (x.glue y).Neutral m := by
  rw [Neutral,← h.mat ht]
  exact hx.mul_left hy

end Tile

end XXZ
