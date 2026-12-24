module

public import XXZ.Stage

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

def commPower {m : ℕ} (A : Op m) (n : ℕ) (B : Op m) := (liouv A)^[n] B

theorem commPower_succ {m : ℕ} (A : Op m) (n : ℕ) (B : Op m) :
    commPower A (n+1) B = liouv A (commPower A n B) :=
  Function.iterate_succ_apply' _ _ _

theorem liouv_sym {m : ℕ} {A B : Op m} (ha : Aᵀ = -A) (hb : Bᵀ = B) :
    (liouv A B)ᵀ = liouv A B := by
  rw [liouv,transpose_sub,transpose_mul,transpose_mul,ha,hb,mul_neg,neg_mul,neg_sub_neg]

theorem commPower_sym {m : ℕ} {A B : Op m} (ha : Aᵀ = -A) (hb : Bᵀ = B) (n : ℕ) :
    (commPower A n B)ᵀ = commPower A n B := by
  induction n with
  | zero => exact hb
  | succ n ih => rw [commPower_succ]; exact liouv_sym ha ih

namespace Atom
variable {m k t q r l : ℕ} {lam : ℝ} {O : Oracle m} {u v : Atom m}
    {us vs : List (Atom m)}

def product (u v : Atom m) : Atom m where
  tile := u.tile.glue v.tile
  rank := u.rank
  fund := u.fund+v.fund
  coeff a := u.coeff a * v.coeff a
  bound := 2*u.bound*v.bound
  nonneg := mul_nonneg (mul_nonneg (by norm_num) u.nonneg) v.nonneg

def orderedTerms (c : ℝ) (u v : Atom m) :=
  if u.tile.compatible v.tile then [(u.product v).scaleBy c] else []

def bracket (u v : Atom m) :=
  if u.tile.seg.touches v.tile.seg then orderedTerms 1 u v ++ orderedTerms (-1) v u
  else []

def brackets (us vs : List (Atom m)) :=
  us.flatMap fun u => vs.flatMap (bracket u)

def iterated (us : List (Atom m)) (n : ℕ) (vs : List (Atom m)) :=
  (brackets us)^[n] vs

theorem Source.product (hu : u.Source lam k O t q) (hv : v.Source lam k O r l)
    (ht : u.tile.seg.touches v.tile.seg) (hc : u.tile.compatible v.tile) :
    (u.product v).Source lam k O (t+r) (q+l) := by
  refine ⟨Tile.glue_fits hu.fits hv.fits,hc.neutral ht hu.neutral hv.neutral,
    (hu.size.widen (Span.env_left _ _)).mul (hv.size.widen (Span.env_right _ _)),?_,?_⟩
  · have hw : ((u.tile.seg.envelope v.tile.seg).width:ℝ) ≤
        u.tile.seg.width + (v.tile.seg.width:ℝ) := by exact_mod_cast ht.width
    change 28*(u.tile.seg.envelope v.tile.seg).width + _ ≤ u.fund+v.fund
    rw [Nat.cast_add]
    linarith only [hw,hu.credit,hv.credit]
  intro a ha
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp ha
  obtain ⟨xs,hx,hxs⟩ := hu.inputs a h₁
  obtain ⟨ys,hy,hys⟩ := hv.inputs a h₂
  exact ⟨_,hx.glue hy ht hc,by rw [List.length_append]; exact Nat.add_le_add hxs hys⟩

theorem Source.orderedTerms (hu : u.Source lam k O t q) (hv : v.Source lam k O r l)
    (ht : u.tile.seg.touches v.tile.seg) (c : ℝ) :
    ∀ w ∈ Atom.orderedTerms c u v, w.Source lam k O (t+r) (q+l) := by
  intro w hw
  rw [Atom.orderedTerms] at hw
  split at hw
  · obtain rfl := List.mem_singleton.mp hw
    exact (hu.product hv ht ‹_›).scaleBy _
  cases hw

theorem Source.bracket (hu : u.Source lam k O t q) (hv : v.Source lam k O r l) :
    ∀ w ∈ Atom.bracket u v, w.Source lam k O (t+r) (q+l) := by
  intro w hw
  rw [Atom.bracket] at hw
  split at hw
  · rename_i ht
    rcases List.mem_append.mp hw with hw|hw
    · exact hu.orderedTerms hv ht _ _ hw
    rw [Nat.add_comm t r,Nat.add_comm q l]
    exact hv.orderedTerms hu ht.symm _ _ hw
  cases hw

theorem source_brackets (hu : ∀ u ∈ us, u.Source lam k O t q)
    (hv : ∀ v ∈ vs, v.Source lam k O r l) :
    ∀ w ∈ brackets us vs, w.Source lam k O (t+r) (q+l) := by
  intro w hw
  obtain ⟨u,ht,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨v,hs,hw⟩ := List.mem_flatMap.mp hw
  exact (hu _ ht).bracket (hv _ hs) _ hw

theorem source_iterated (hu : ∀ u ∈ us, u.Source lam k O 1 3)
    (hv : ∀ v ∈ vs, v.Source lam k O 1 1) (n : ℕ) :
    ∀ w ∈ iterated us n vs, w.Source lam k O (n+1) (3*n+1) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [iterated,Function.iterate_succ_apply',show n+1+1=1+(n+1) by omega,
      show 3*(n+1)+1=3+(3*n+1) by omega]
    exact source_brackets hu ih

theorem ordered_value (c : ℝ) (hu : u.tile.fits m) (ht : u.tile.seg.touches v.tile.seg)
    (a : Fields m) :
    value (orderedTerms c u v) a = c • (op a u * op a v) := by
  rw [orderedTerms]
  split
  · rename_i hc
    rw [value_singleton,scaleBy_op,op,op,op,Matrix.smul_mul,Matrix.mul_smul,
      hc.mat ht,smul_smul (u.coeff a) (v.coeff a)]
    rfl
  rename_i hc
  rw [value_nil,op,op,Matrix.smul_mul,Matrix.mul_smul,Tile.incompatible_mat hc hu,
    smul_zero,smul_zero,smul_zero]

theorem bracket_value (hu : u.tile.fits m) (hv : v.tile.fits m) (a : Fields m) :
    value (bracket u v) a = liouv (op a u) (op a v) := by
  rw [bracket]
  split
  · rename_i ht
    rw [value_append,ordered_value _ hu ht,ordered_value _ hv ht.symm,
      one_smul,neg_one_smul,liouv,sub_eq_add_neg]
  rename_i ht
  rw [value_nil]
  exact ((op_local u a).liouv_zero (op_local v a)
    (Set.disjoint_left.mpr fun i hi hj => ht ⟨i,hi,hj⟩)).symm

theorem brackets_value (hu : ∀ u ∈ us, u.tile.fits m) (hv : ∀ v ∈ vs, v.tile.fits m)
    (a : Fields m) : value (brackets us vs) a = liouv (value us a) (value vs a) := by
  have he (u : Atom m) (hm : u.tile.fits m) :
      value (vs.flatMap (bracket u)) a = liouv (op a u) (value vs a) := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons,value_append,bracket_value hm (hv _ List.mem_cons_self),
        ih (fun w hw => hv w (List.mem_cons_of_mem _ hw)),value_cons,liouv_add]
  unfold brackets
  induction us with
  | nil => simp
  | cons u us ih =>
    rw [List.flatMap_cons,value_append,he u (hu _ List.mem_cons_self),
      ih (fun w hw => hu w (List.mem_cons_of_mem _ hw)),value_cons,add_liouv]

theorem iterated_value (hu : ∀ u ∈ us, u.Source lam k O 1 3)
    (hv : ∀ v ∈ vs, v.Source lam k O 1 1) (n : ℕ) (a : Fields m) :
    value (iterated us n vs) a = commPower (value us a) n (value vs a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [commPower_succ,← ih]
    have he : iterated us (n+1) vs = brackets us (iterated us n vs) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,brackets_value (fun _ h => (hu _ h).fits)
      (fun _ h => (source_iterated hu hv n _ h).fits)]

end Atom

end XXZ
