module

public import XXZ.Resolution

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

namespace Span

variable {I J : Span} {m a b : ℕ}

def around (I : Span) (a b : ℕ) : Span :=
  ⟨I.left-a,I.right+b,(Nat.sub_le _ _).trans_lt (I.proper.trans_le (Nat.le_add_right _ _))⟩

def padded (I : Span) (m r : ℕ) := I.around r (min r (m-1-I.right))

theorem around_covers (I : Span) (a b : ℕ) : (I.around a b).covers I :=
  ⟨Nat.sub_le _ _, Nat.le_add_right _ _⟩

theorem around_mono {a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    (I.around a' b').covers (I.around a b) := ⟨Nat.sub_le_sub_left ha _,Nat.add_le_add_left hb _⟩

theorem around_iff : (I.around a b).covers J ↔
    I.left - J.left ≤ a ∧ J.right - I.right ≤ b := by
  unfold covers around
  simp only
  omega

theorem around_hull (I J : Span) :
    I.around (I.left-J.left) (J.right-I.right) = I.envelope J := by
  apply Span.ext <;> simp only [around,envelope] <;> omega

theorem padded_fits (h : I.right < m) (r : ℕ) : (I.padded m r).right < m := by
  change I.right + min r (m-1-I.right) < m
  omega

theorem padded_covers (I : Span) (m r : ℕ) : (I.padded m r).covers I := I.around_covers _ _

theorem padded_width (I : Span) (m r : ℕ) : (I.padded m r).width ≤ I.width+2*r := by
  simp only [padded,around,width]
  omega

theorem padded_bound (I : Span) (m k : ℕ) :
    ((I.padded m (radius k)).width:ℝ) ≤ I.width + wave k/14 := by
  have hr : ((I.padded m (radius k)).width:ℝ) ≤ I.width + 2*(radius k:ℝ) := by
    exact_mod_cast I.padded_width m (radius k)
  linarith [radius_upper k]

end Span

namespace Tile

variable {I : Span} {x y : Tile} {m i : ℕ} {s t : Config m}

/-- Extends a matrix tile to a larger support by attaching diagonal spin
projections on the added sites. -/
def pad (x : Tile) (I : Span) (f : ℕ → Bool) : Tile where
  seg := I
  bits i := if i ∈ I.points then
      if i ∈ x.seg.points then x.bits i else (f i,f i)
    else (false,false)
  clear _ h := ite_eq_right h

@[simp] theorem pad_seg (x : Tile) (I : Span) (f : ℕ → Bool) : (x.pad I f).seg = I := rfl

theorem beneath_pad (h : I.covers x.seg) (f : ℕ → Bool) : x.Beneath (x.pad I f) := by
  refine ⟨h,fun i hi => ?_,fun i hi => ?_⟩
  · simp only [pad,ite_eq_left hi,ite_eq_left (h.points hi)]
  have hp : i ∈ I.points := flip_mem hi
  unfold flip pad at hi
  simp only [ite_eq_left hp] at hi
  split at hi
  · exact hi
  exact (hi rfl).elim

theorem Acts.pad_iff (h : x.Acts s t) (hi : I.covers x.seg) (f : ℕ → Bool) :
    (x.pad I f).Acts s t ↔
      ∀ i : Fin m, i.val ∈ I.points → i.val ∉ x.seg.points → f i.val = s i := by
  constructor
  · intro ha i hb hc
    have he := ha.on i hb
    simp only [Tile.pad,ite_eq_left hb,ite_eq_right hc] at he
    exact congrArg Prod.fst he
  intro ha
  constructor
  · intro i hb
    change i.val ∈ I.points at hb
    simp only [Tile.pad,ite_eq_left hb]
    split
    · exact h.on i ‹_›
    rename_i hc
    rw [ha i hb hc,h.off i hc]
  intro i hb
  exact h.off i fun hh => hb (hi.points hh)

theorem Acts.equality (hx : x.Acts s t) (hy : y.Acts s t)
    (hm : x.fits m) (he : x.seg = y.seg) : x = y := by
  refine Tile.ext he (funext fun i => ?_)
  by_cases hi : i ∈ x.seg.points
  · let j : Fin m := ⟨i,fits_point hm hi⟩
    exact (hx.on j hi).trans (hy.on j (he ▸ hi)).symm
  exact (x.clear i hi).trans (y.clear i (he ▸ hi)).symm

def extensions (x : Tile) (I : Span) : Finset Tile :=
  (I.points \ x.seg.points).powerset.image fun p => x.pad I (fun i => decide (i ∈ p))

theorem ext_card (h : I.covers x.seg) :
    #(x.extensions I) ≤ 2^(I.width-x.seg.width) := by
  apply card_image_le.trans
  rw [card_powerset,card_sdiff_of_subset h.points,Span.card_points,Span.card_points,
    Nat.add_sub_add_right]

theorem ext_info (h : I.covers x.seg) (hy : y ∈ x.extensions I) : y.seg = I ∧ x.Beneath y := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp hy
  exact ⟨rfl,beneath_pad h _⟩

theorem Acts.extend (hx : x.Acts s t) (h : I.covers x.seg) :
    ∃ y ∈ x.extensions I, y.Acts s t := by
  let p := (I.points \ x.seg.points).filter fun i => ∃ j : Fin m, i = j.val ∧ s j = true
  let f (i : ℕ) := decide (i ∈ p)
  refine ⟨x.pad I f,mem_image.mpr ⟨p,mem_powerset.mpr (filter_subset _ _),rfl⟩,
    (hx.pad_iff h f).mpr ?_⟩
  intro i hi hb
  apply Bool.eq_iff_iff.mpr
  simp only [f,decide_eq_true_eq,p,mem_filter,Finset.mem_sdiff]
  constructor
  · rintro ⟨_,j,hj,he⟩
    exact (Fin.ext hj).symm ▸ he
  exact fun he => ⟨⟨hi,hb⟩,i,rfl,he⟩

theorem sum_extensions (h : I.covers x.seg) (hm : I.right < m) :
    ∑ y ∈ x.extensions I, y.mat m = x.mat m := by
  ext s t
  rw [Matrix.sum_apply]
  by_cases hx : x.Acts s t
  · obtain ⟨y,hy,ha⟩ := hx.extend h
    have he := (ext_info h hy).1
    rw [sum_eq_single_of_mem y hy,ha.entry,hx.entry]
    intro z hz hn
    have he' := (ext_info h hz).1
    exact mat_zero fun hb => hn (hb.equality ha (show z.fits m by rw [fits,he']; exact hm)
      (he'.trans he.symm))
  rw [mat_zero hx]
  exact sum_eq_zero fun y hy => mat_zero (fun ha => hx ((ext_info h hy).2.acts ha))

end Tile

namespace Tile

variable {x w : Tile} {m : ℕ} {s t : Config m}

def effect (w : Tile) (s t : Config m) := w.mat m s s - w.mat m t t
def delta (w x : Tile) (m : ℕ) := w.effect (x.row m) (x.col m)

theorem effect_le (w : Tile) (s t : Config m) : |w.effect s t| ≤ 1 := by
  rw [effect,mat_apply,mat_apply]
  split_ifs <;> norm_num

theorem effect_rev (w : Tile) (s t : Config m) : w.effect t s = - w.effect s t := by
  unfold effect
  ring

theorem effect_ne (h : w.effect s t ≠ 0) : ∃ i : Fin m, i.val ∈ w.seg.points ∧ s i ≠ t i := by
  by_contra! he
  exact h (sub_eq_zero.mpr ((w.mat_local _).diag_eq s t he))

theorem effect_bit (h : w.effect s t ≠ 0) (i : Fin m) (hi : i.val ∈ w.seg.points)
    (he : s i = t i) : w.bits i.val = (s i,t i) := by
  by_cases hs : w.Acts s s
  · rw [hs.on i hi,he]
  have ht : w.Acts t t := by
    by_contra hn
    apply h
    rw [effect,mat_zero hs,mat_zero hn,sub_self]
  rw [ht.on i hi,he]

theorem Acts.effect (hx : x.Acts s t) (hw : x.seg.covers w.seg) :
    w.effect s t = w.delta x m := by
  unfold delta Tile.effect
  have hl := w.mat_local m
  exact congrArg₂ (· - ·) (hl.diag_eq _ _ fun i hi => congrArg Prod.fst
    (hx.on i (hw.points hi)).symm) (hl.diag_eq _ _ fun i hi => congrArg Prod.snd
    (hx.on i (hw.points hi)).symm)

theorem Acts.touches (hx : x.Acts s t) (hw : w.effect s t ≠ 0) :
    x.seg.touches w.seg := by
  obtain ⟨i,hi,hn⟩ := effect_ne hw
  exact ⟨i.val,flip_mem ((hx.flip _).mpr hn),hi⟩

def attach (x w : Tile) := x.pad (x.seg.envelope w.seg) (fun i => (w.bits i).1)

@[simp] theorem attach_seg (x w : Tile) : (x.attach w).seg = x.seg.envelope w.seg := rfl

theorem attach_fits (hx : x.fits m) (hw : w.fits m) : (x.attach w).fits m := max_lt hx hw

theorem beneath_attach (x w : Tile) : x.Beneath (x.attach w) := beneath_pad (Span.env_left _ _) _

theorem Acts.attach (hx : x.Acts s t) (hw : w.effect s t ≠ 0) :
    (x.attach w).Acts s t := by
  apply (hx.pad_iff (Span.env_left _ _) _).mpr
  intro i hi hn
  rw [(hx.touches hw).points,mem_union] at hi
  exact congrArg Prod.fst (effect_bit hw i (hi.resolve_left hn) (hx.off _ hn))

theorem attached_touches (h : w.delta (x.attach w) m ≠ 0) : x.seg.touches w.seg :=
  ((beneath_attach x w).acts ((x.attach w).canonical m)).touches h

theorem delta_match (hx : x.fits m) (hw : x.seg.covers w.seg) (h : w.delta x m ≠ 0) :
    ∀ i ∈ w.seg.points, ¬ x.flip i → x.bits i = w.bits i := by
  intro i hi he
  let j : Fin m := ⟨i,fits_point hx (hw.points hi)⟩
  have hb := effect_bit (s := x.row m) (t := x.col m) (w := w) h j hi
    (not_not.mp he)
  exact hb.symm

/-- Only one exterior spin pattern is possible when a diagonal difference
is nonzero. No sum over all spins in the far part is required. -/
theorem attach_entry (x w : Tile) (s t : Config m) :
    x.mat m s t * w.effect s t = (x.attach w).mat m s t * w.delta (x.attach w) m := by
  by_cases ha : (x.attach w).Acts s t
  · rw [ha.entry,((x.beneath_attach w).acts ha).entry,ha.effect (Span.env_right _ _)]
  rw [mat_zero ha,zero_mul]
  by_contra hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
  exact ha ((mat_ne.mp h₁).attach h₂)

theorem attach_parents {k t : ℕ} {f : Key → Prop} {F : ℝ} {xs : List Stamp} {v : Stamp}
    (hp : Parents f k t x F xs) (hv : Realized f v) (hr : v.rank ≤ k) (hd : v.tile.diagonal)
    (hm : (x.attach v.tile).fits m) (h : v.tile.delta (x.attach v.tile) m ≠ 0) :
    Parents f k t (x.attach v.tile) (F+v.fund) (v::xs) :=
  hp.diagonal hv hr hd (beneath_attach _ _) (Span.env_right _ _)
    (delta_match hm (Span.env_right _ _) h) (attached_touches h).bonds.subset

end Tile

end XXZ
