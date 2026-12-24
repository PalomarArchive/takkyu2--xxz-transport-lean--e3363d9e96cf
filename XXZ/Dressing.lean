module

public import XXZ.Inverses

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

namespace Atom
variable {m : ℕ} {us : List (Atom m)} {u v w : Atom m} {s t : Config m} {a : Fields m}

theorem value_cons (u : Atom m) (us : List (Atom m)) (a : Fields m) :
    value (u::us) a = op a u + value us a := rfl

@[simp] theorem value_nil (a : Fields m) : value [] a = 0 := rfl

theorem value_append (us vs : List (Atom m)) (a : Fields m) :
    value (us++vs) a = value us a + value vs a := collect_append _ _ _

theorem value_singleton (u : Atom m) (a : Fields m) : value [u] a = op a u := by
  rw [value_cons,value_nil,add_zero]

theorem value_flat {α : Type*} (xs : List α) (f : α → List (Atom m)) (a : Fields m) :
    value (xs.flatMap f) a = collect xs (fun x => value (f x) a) := collect_flat _ _ _

theorem collect_apply {α : Type*} (xs : List α) (f : α → Op m) (s t : Config m) :
    collect xs f s t = collect xs (fun x => f x s t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [collect_cons,Matrix.add_apply,ih,collect_cons]

theorem op_apply (a : Fields m) (u : Atom m) (s t : Config m) :
    op a u s t = u.coeff a * u.tile.mat m s t := rfl

theorem op_zero (he : ¬ u.tile.Acts s t) (a : Fields m) : op a u s t = 0 := by
  rw [op_apply,Tile.mat_zero he,mul_zero]

theorem boost_apply (u : Atom m) (f : Scalar m) (b : ℝ) (hb : 0 ≤ b) (a : Fields m)
    (s t : Config m) : op a (u.boost f b hb) s t = op a u s t * f a := by
  simp only [op_apply,boost]
  ring

theorem decorate_apply (u : Atom m) (d : ℝ) (f : Scalar m) (a : Fields m) (s t : Config m) :
    op a (u.decorate d f) s t = op a u s t * f a := boost_apply _ _ _ _ _ _ _

theorem dress_apply (u v : Atom m) (a : Fields m) (s t : Config m) :
    op a (u.dress v) s t = op a u s t * shift s t a v := by
  simp only [op_apply,dress,shift]
  linear_combination -u.coeff a * v.coeff a * Tile.attach_entry u.tile v.tile s t

theorem apply_dead (h : ¬u.live v) (a : Fields m) (s t : Config m) :
    op a (u.dress v) s t = 0 := by
  have he : v.tile.delta (u.tile.attach v.tile) m = 0 := not_not.mp h
  simp only [op_apply,dress,he,zero_mul,mul_zero]

theorem core_apply (d : ℝ) (ds : List (Atom m)) (u : Atom m) (a : Fields m) (s t : Config m) :
    op a (core d ds u) s t = op a u s t * safeInv d (profile ds u.tile.seg s t a 0 0) := by
  rw [core,decorate_apply,profile_zero]
  by_cases h : u.tile.Acts s t
  · rw [testGap_apply h]
  rw [op_zero h,zero_mul,zero_mul]

theorem edge_apply (d : ℝ) (ds : List (Atom m)) (u v : Atom m) (a : Fields m) (s t : Config m) :
    let S := grid ds u.tile.seg
    value (edgeTerms d ds u v) a s t =
      op a u s t * S.single (shift s t a) d (fieldGap s t a) v := by
  intro S
  change _ = op a u s t * (shift s t a v *
    Rect.linear d (profile ds u.tile.seg s t a) (S.p v) (S.q v))
  rw [← mul_assoc,← dress_apply,edgeTerms]
  split
  · rw [value_singleton,fringe,decorate_apply]
    by_cases h : (u.dress v).tile.Acts s t
    · have hg := profile_congr h (show (u.dress v).tile.seg.covers
        (u.tile.seg.around (S.p v) (S.q v)) by
          unfold S; rw [single_hull]; exact .refl _) ds a
      rw [Rect.linear_congr d hg]
    rw [op_zero h,zero_mul,zero_mul]
  rename_i h
  rw [apply_dead h,zero_mul,value_nil,Matrix.zero_apply]

theorem pair_apply (d : ℝ) (ds : List (Atom m)) (u v w : Atom m) (a : Fields m) (s t : Config m) :
    let S := grid ds u.tile.seg
    value (cornerTerms d ds u v w) a s t =
      op a u s t * S.double (shift s t a) d (fieldGap s t a) (v,w) := by
  intro S
  change _ = op a u s t * ((if S.cross v w then shift s t a v * shift s t a w else 0) *
    Rect.quadratic d (profile ds u.tile.seg s t a) (S.p v) (S.q w))
  rw [cornerTerms]
  by_cases hp : S.cross v w
  · rw [ite_eq_left hp,← mul_assoc,← mul_assoc,← dress_apply,← dress_apply]
    by_cases hv : u.live v
    · by_cases hw : (u.dress v).live w
      · rw [ite_eq_left ⟨hp,hv,hw⟩,value_singleton,corner,decorate_apply]
        by_cases h : ((u.dress v).dress w).tile.Acts s t
        · have hg := profile_congr h (show ((u.dress v).dress w).tile.seg.covers
            (u.tile.seg.around (S.p v) (S.q w)) by
              rw [pair_hull hp]; exact .refl _) ds a
          rw [Rect.quadratic_congr d hg]
        rw [op_zero h,zero_mul,zero_mul]
      rw [ite_eq_right (fun h => hw h.2.2),apply_dead hw,zero_mul,value_nil,Matrix.zero_apply]
    rw [ite_eq_right (fun h => hv h.2.1),dress_apply,apply_dead hv,zero_mul,zero_mul,
      value_nil,Matrix.zero_apply]
  rw [ite_eq_right (fun h => hp h.1),ite_eq_right hp,zero_mul,mul_zero,value_nil,Matrix.zero_apply]

theorem inverse_apply (d : ℝ) (ds : List (Atom m)) (u : Atom m) (a : Fields m) (s t : Config m) :
    let S := grid ds u.tile.seg
    value (inverseTerms d ds u) a s t = op a u s t *
      (safeInv d (profile ds u.tile.seg s t a 0 0) +
        collect ds (S.single (shift s t a) d (fieldGap s t a)) +
        collect S.pairs.items (S.double (shift s t a) d (fieldGap s t a))) := by
  intro S
  rw [inverseTerms,value_cons,value_append,value_flat,value_flat,Matrix.add_apply,
      Matrix.add_apply,collect_apply,collect_apply,core_apply]
  simp only [value_flat,collect_apply,edge_apply,pair_apply]
  rw [mul_collect]
  have he : ∀ v, collect ds (fun w => op a u s t *
      S.double (shift s t a) d (fieldGap s t a) (v,w)) =
      op a u s t * collect ds (fun w => S.double (shift s t a) d (fieldGap s t a) (v,w)) :=
    fun _ => mul_collect _ _ _
  change _ + (_ + collect ds (fun v => collect ds (fun w =>
    op a u s t * S.double (shift s t a) d (fieldGap s t a) (v,w)))) = _
  simp only [he]
  rw [mul_collect]
  have hf : collect S.pairs.items (S.double (shift s t a) d (fieldGap s t a)) =
      collect ds (fun v => collect ds (fun w =>
        S.double (shift s t a) d (fieldGap s t a) (v,w))) :=
    Rect.pair_sum ds ds (S.double _ _ _)
  rw [hf,mul_add,mul_add,add_assoc]

variable {lam : ℝ} {k : ℕ} {ds : List (Atom m)} {x : Tile}

def extractor (lam : ℝ) (k : ℕ) (ds : List (Atom m)) (u : Atom m) :=
  inverseTerms (gain lam k) ds (u.bright lam k ds)

theorem Stock.extractor_value (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hm : u.tile.fits m) (hx : x.Beneath u.tile)
    (he : u.tile.seg = x.seg.padded m (radius k)) (a : Fields m) (s t : Config m) :
    value (extractor lam k ds u) a s t =
      op a (u.bright lam k ds) s t * safeInv (gain lam k) (gap ds s t a) := by
  rw [extractor,inverse_apply]
  by_cases hy : u.tile.Acts s t
  · let S := grid ds u.tile.seg
    have hp : ∀ i ∈ S.items, S.p i ≤ m := fun i _ =>
      le_trans (Nat.sub_le _ _) (u.tile.seg.proper.le.trans (le_of_lt hm))
    have hq : ∀ i ∈ S.items, S.q i ≤ m := fun i hi =>
      (Nat.sub_le _ _).trans (Nat.le_of_lt (hs.valid _ hi).fits)
    have hw := Rect.Grid.inverse (s := S) (r := shift s t a) (e := fieldGap s t a)
      (gain_pos _ _) (hs.near hl hx he hy a) hp hq
    have hbase : S.energy (shift s t a) (fieldGap s t a) 0 0 = testGap ds u.tile a :=
      (profile_zero ds _ s t a).trans (testGap_apply hy ds a)
    rw [hbase] at hw
    have hb : op a (u.bright lam k ds) s t =
        op a u s t * switch (gain lam k) (testGap ds u.tile a) := boost_apply _ _ _ _ _ _ _
    rw [hb,mul_assoc,mul_assoc]
    change op a u s t * (switch _ _ * (safeInv _ (profile ds u.tile.seg s t a 0 0) + _ + _)) = _
    rw [profile_zero,testGap_apply hy]
    exact congrArg (op a u s t * ·) hw.symm
  rw [op_zero (u := u.bright lam k ds) hy,zero_mul,zero_mul]

theorem Stock.extractor_eq (hs : Stock lam k ds) (hl : 64 ≤ lam)
    (hd : ∀ v ∈ ds, v.tile.diagonal) (hm : u.tile.fits m) (hx : x.Beneath u.tile)
    (he : u.tile.seg = x.seg.padded m (radius k)) (a : Fields m) :
    liouv (value (extractor lam k ds u) a) (diagonalPart ds a) =
      -op a (u.bright lam k ds) := by
  ext s t
  rw [liouv,diag_eq hd,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.neg_apply,hs.extractor_value hl hm hx he]
  by_cases hy : u.tile.Acts s t
  · by_cases ha : switch (gain lam k) (testGap ds u.tile a) = 0
    · rw [bright,boost_apply,ha]
      ring
    have hc := (hs.full_gap hm hl hx he hy a).safe (gain_pos lam k).le ha
    have hn := safeInv_ne hc
    rw [safeInv_eq (gain_pos lam k) hc]
    rw [gap_eq] at hn ⊢
    field_simp
    ring
  rw [op_zero (u := u.bright lam k ds) hy]
  ring

end Atom

end XXZ
