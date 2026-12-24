module

public import XXZ.Atoms

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

variable {m : ℕ} {a : Fields m} {x : Tile} {s t : Config m}

def fieldEnergy (a : Fields m) (s : Config m) :=
  ∑ i : Fin m, a i * zval s i.val

def fieldOp (a : Fields m) : Op m := Matrix.diagonal (fieldEnergy a)

def fieldGap (s t : Config m) (a : Fields m) :=
  ∑ i : Fin m, a i * (zval s i.val - zval t i.val)

theorem fieldGap_eq (s t : Config m) (a : Fields m) :
    fieldGap s t a = fieldEnergy a s - fieldEnergy a t := by
  simp only [fieldGap,fieldEnergy,mul_sub,sum_sub_distrib]

theorem fieldGap_rev (s t : Config m) (a : Fields m) :
    fieldGap t s a = - fieldGap s t a := by
  rw [fieldGap_eq,fieldGap_eq,neg_sub]

theorem zval_same (i : Fin m) (he : s i = t i) : zval s i.val = zval t i.val := by
  simp [zval,i.isLt,he]

theorem abs_zval_diff (s t : Config m) (i : Fin m) :
    |zval s i.val - zval t i.val| = if s i = t i then 0 else 1 := by
  simp only [zval,dite_eq_left i.isLt,Fin.eta]
  cases s i <;> cases t i <;> norm_num

theorem fieldGap_change (s t : Config m) (x : Fields m) (i : Fin m) (u v : ℝ) :
    |fieldGap s t (Function.update x i u) - fieldGap s t (Function.update x i v)| =
    |u-v| * (if s i = t i then 0 else 1) := by
  rw [fieldGap,fieldGap,← sum_sub_distrib]
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hn => by
    rw [Function.update_of_ne hn,Function.update_of_ne hn,sub_self])]
  rw [Function.update_self,Function.update_self,← sub_mul,abs_mul,abs_zval_diff]

theorem Tile.Acts.field (hx : x.Acts s t) (a : Fields m) :
    fieldGap s t a = fieldGap (x.row m) (x.col m) a := by
  apply sum_congr rfl
  intro i _
  by_cases hi : i.val ∈ x.seg.points
  · have hr : x.row m i = s i := congrArg Prod.fst (hx.on _ hi)
    have hc : x.col m i = t i := congrArg Prod.snd (hx.on _ hi)
    rw [zval_same i hr,zval_same i hc]
  rw [zval_same i (hx.off i hi),zval_same i ((x.canonical m).off i hi)]
  simp

theorem Tile.Acts.field_regular (hx : x.Acts s t) : Regular x.seg 1 (fieldGap s t) := by
  constructor
  · unfold fieldGap
    fun_prop
  · intro a b he
    apply sum_congr rfl
    intro i _
    by_cases hi : i.val ∈ x.seg.points
    · rw [he i hi]
    rw [zval_same i (hx.off i hi),sub_self,mul_zero,mul_zero]
  · intro a i u v
    rw [fieldGap_change,one_mul]
    split
    · rw [mul_zero]
      exact abs_nonneg _
    rw [mul_one]

theorem field_steep {f : Scalar m} (hf : Changes (1/2) f) {i : Fin m}
    (hi : s i ≠ t i) : Steep (fun x => fieldGap s t x + f x) i := by
  intro a u v
  let p := Function.update a i u
  let q := Function.update a i v
  have he := fieldGap_change s t a i u v
  rw [ite_eq_right hi,mul_one] at he
  have hc := hf a i u v
  have ht := abs_sub (fieldGap s t p - fieldGap s t q + (f p-f q)) (f p-f q)
  rw [add_sub_cancel_right] at ht
  rw [add_sub_add_comm]
  unfold p q at ht
  linarith only [ht,he,hc]

namespace Atom

variable {lam : ℝ} {us : List (Atom m)} {u : Atom m} {I : Span}

def shift (s t : Config m) (a : Fields m) (u : Atom m) := u.coeff a * u.tile.effect s t

def energy (us : List (Atom m)) (a : Fields m) (s : Config m) :=
  fieldEnergy a s + collect us (fun u => u.coeff a * u.tile.mat m s s)

def diagonalPart (us : List (Atom m)) (a : Fields m) := fieldOp a + value us a

def gap (us : List (Atom m)) (s t : Config m) (a : Fields m) :=
  fieldGap s t a + collect us (shift s t a)

theorem value_apply (us : List (Atom m)) (a : Fields m) (s t : Config m) :
    value us a s t = collect us (fun u => u.coeff a * u.tile.mat m s t) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    change (op a u + value us a) s t = _
    rw [Matrix.add_apply,ih,collect_cons]
    rfl

theorem diag_eq (hd : ∀ u ∈ us, u.tile.diagonal) (a : Fields m) :
    diagonalPart us a = Matrix.diagonal (energy us a) := by
  ext s t
  rw [diagonalPart,fieldOp,Matrix.add_apply,value_apply,Matrix.diagonal_apply,Matrix.diagonal_apply]
  by_cases he : s = t
  · subst t
    rw [ite_eq_left rfl,ite_eq_left rfl]
    rfl
  rw [ite_eq_right he,ite_eq_right he,zero_add]
  apply Eq.trans _ (collect_zero us)
  apply collect_congr
  intro u hu
  rw [Tile.mat_zero (show ¬u.tile.Acts s t from fun h => he (h.eq (hd u hu))),mul_zero]

theorem gap_eq (us : List (Atom m)) (s t : Config m) (a : Fields m) :
    gap us s t a = energy us a s - energy us a t := by
  rw [gap,fieldGap_eq,energy,energy,add_sub_add_comm,← collect_sub]
  congr 1
  exact collect_congr fun _ _ => mul_sub _ _ _

def grid (us : List (Atom m)) (I : Span) : Rect.Grid (Atom m) :=
  ⟨us,fun u => I.left-u.tile.seg.left,fun u => u.tile.seg.right-I.right⟩

def profile (us : List (Atom m)) (I : Span) (s t : Config m) (a : Fields m) :=
  (grid us I).energy (shift s t a) (fieldGap s t a)

def localGap (us : List (Atom m)) (I : Span) (s t : Config m) (a : Fields m) :=
  fieldGap s t a + collect us (fun u => if I.covers u.tile.seg then shift s t a u else 0)

def testGap (us : List (Atom m)) (y : Tile) : Scalar m :=
  localGap us y.seg (y.row m) (y.col m)

theorem profile_eq (us : List (Atom m)) (I : Span) (s t : Config m) (a : Fields m) (p q : ℕ) :
    profile us I s t a p q = localGap us (I.around p q) s t a := by
  unfold profile grid Rect.Grid.energy Rect.Grid.box localGap collect
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp only [Span.around_iff]

theorem profile_zero (us : List (Atom m)) (I : Span) (s t : Config m) (a : Fields m) :
    profile us I s t a 0 0 = localGap us I s t a := by
  rw [profile_eq,show I.around 0 0 = I by rfl]

theorem on_support (hx : x.Acts s t) (hi : x.seg.covers I) (us : List (Atom m)) (a : Fields m) :
    localGap us I s t a = localGap us I (x.row m) (x.col m) a := by
  rw [localGap,localGap,hx.field a]
  congr 1
  apply collect_congr
  intro u _
  split
  · rename_i hu
    unfold shift
    rw [hx.effect (hi.trans hu)]
    rfl
  rfl

theorem testGap_apply (hx : x.Acts s t) (us : List (Atom m)) (a : Fields m) :
    localGap us x.seg s t a = testGap us x a := on_support hx (.refl _) us a

theorem testGap_rev (us : List (Atom m)) (x : Tile) (a : Fields m) :
    testGap us x.rev a = -testGap us x a := by
  change localGap us x.seg (x.col m) (x.row m) a = -localGap us x.seg (x.row m) (x.col m) a
  rw [localGap,localGap,fieldGap_rev,neg_add]
  congr 1
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [collect_cons,collect_cons,ih,neg_add]
    split
    · simp only [shift,Tile.effect_rev u.tile (x.row m) (x.col m),mul_neg]
    norm_num

end Atom

end XXZ
