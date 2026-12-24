module

public import XXZ.Inheritance

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Stamp

def Stamp.rev (z : Stamp) : Stamp := ⟨z.tile.rev,z.rank,z.fund⟩

@[simp] theorem Stamp.rev_rev (z : Stamp) : z.rev.rev = z := by
  cases z
  simp [Stamp.rev]

/-- An algebraic term and its transpose can both be used in a commutator. -/
def Realized (f : Key → Prop) (z : Stamp) := History f z ∧ History f z.rev

variable {k t q : ℕ} {f g : Key → Prop} {v w : Stamp} {x y z : Tile}
    {xs ys : List Stamp} {F G : ℝ}

theorem Realized.rev (h : Realized f v) : Realized f v.rev := ⟨h.2,by simpa using h.1⟩

theorem Realized.bond (f : Key → Prop) (h : y.seg.width = 1) : Realized f (.bond y) :=
  ⟨.bond _ h,.bond y.rev h⟩

theorem Realized.transfer (h : Realized f v) (he : ∀ u, u.1 < v.rank → f u → g u) :
    Realized g v := ⟨h.1.transfer he,h.2.transfer he⟩

theorem tiles_rev (xs : List Stamp) : tiles (xs.map Stamp.rev) = (tiles xs).map Tile.rev := by
  simp only [tiles,List.map_map]
  rfl

theorem tiles_append (xs ys : List Stamp) : tiles (xs++ys) = tiles xs ++ tiles ys := List.map_append

theorem funds_append (xs ys : List Stamp) : funds (xs++ys) = funds xs + funds ys := by
  simp [funds]

theorem weights_append (xs ys : List Stamp) : weights (xs++ys) = weights xs + weights ys := by
  simp [weights]

theorem Carries.extend {cs : List Tile} (h : Carries x cs) (he : x.Beneath y) : Carries y cs :=
  ⟨fun a ha => he.1.trans (h.inside a ha),fun i hi => mt (he.2.2 i) (h.quiet _ hi),
    fun a ha i hi hr => (he.2.1 _ ((h.inside _ ha).points hi)).trans (h.matchBits a ha i hi hr)⟩

theorem add_support {cs : List Tile} (h : y.seg.bonds ⊆ x.seg.bonds ∪ z.seg.bonds) :
    #(gaps y.seg (z::cs)) ≤ #(gaps x.seg cs) := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  change usesBond z i + timesOn cs i = 0 at he
  rw [Nat.add_eq_zero_iff,usesBond] at he
  have hz : i ∉ z.seg.bonds := by intro hz; simp [hz] at he
  exact mem_filter.mpr ⟨(mem_union.mp (h hi)).resolve_right hz,he.2⟩

/-- Intermediate state of a commutator product before final sorting; `deg`
counts off-diagonal inputs and `F` sums all input funds, including diagonal
inputs attached to inverse factors. -/
structure Parents (f : Key → Prop) (k t : ℕ) (x : Tile) (F : ℝ) (xs : List Stamp) : Prop where
  present : ∀ a ∈ xs, Realized f a
  total : funds xs = F
  size : t ≤ xs.length
  stages : ∀ a ∈ xs, a.rank ≤ k
  heavy : t*wave k ≤ weights xs
  gaps : (#(XXZ.gaps x.seg (tiles xs)):ℝ) ≤ t*wave k/14
  carries : Carries x (tiles xs)

namespace Parents

theorem start (hv : Realized f v) (hr : v.rank = k) (he : v.tile.Beneath x)
    (hw : (x.seg.width:ℝ) ≤ v.tile.seg.width + wave k/14) :
    Parents f k 1 x v.fund [v] := by
  refine ⟨by simpa using hv,by simp [funds],le_rfl,by simp [hr],
    by simp [weights,Stamp.weight,hr],?_,.single he⟩
  have hg : XXZ.gaps x.seg [v.tile] = x.seg.bonds \ v.tile.seg.bonds := by
    ext i
    simp only [XXZ.gaps,mem_filter,timesOn,List.map_singleton,List.sum_singleton,
      usesBond,ite_eq_right_iff,one_ne_zero,imp_false]
    exact Finset.mem_sdiff.symm
  change (#(XXZ.gaps x.seg [v.tile]):ℝ) ≤ _
  rw [hg,card_sdiff_of_subset he.1.bonds,Span.card_bonds,Span.card_bonds,
      Nat.cast_sub he.1.narrow,Nat.cast_one]
  linarith

theorem rev (h : Parents f k t x F xs) : Parents f k t x.rev F (xs.map Stamp.rev) := by
  refine ⟨?_,?_,by simpa using h.size,?_,?_,?_,by rw [tiles_rev]; exact h.carries.rev⟩
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact (h.present b hb).rev
  · unfold funds
    rw [List.map_map]
    exact h.total
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h.stages b hb
  · unfold weights
    rw [List.map_map]
    exact h.heavy
  · rw [tiles_rev,gaps_rev]
    exact h.gaps

theorem perm (h : Parents f k t x F xs) (hp : ys.Perm xs) : Parents f k t x F ys := by
  have he : (tiles ys).Perm (tiles xs) := hp.map _
  exact ⟨fun a ha => h.present _ (hp.mem_iff.mp ha),(hp.map _).sum_eq.trans h.total,
    h.size.trans_eq hp.length_eq.symm,fun a ha => h.stages _ (hp.mem_iff.mp ha),
    h.heavy.trans_eq (hp.map _).sum_eq.symm,by rw [perm_gaps _ he]; exact h.gaps,
    h.carries.perm he⟩

theorem diagonal (h : Parents f k t x F xs) (hv : Realized f v) (hr : v.rank ≤ k)
    (hd : v.tile.diagonal) (he : x.Beneath y) (hs : y.seg.covers v.tile.seg)
    (hb : ∀ i ∈ v.tile.seg.points, ¬ y.flip i → y.bits i = v.tile.bits i)
    (hw : y.seg.bonds ⊆ x.seg.bonds ∪ v.tile.seg.bonds) :
    Parents f k t y (F+v.fund) (v::xs) := by
  refine ⟨?_,?_,le_trans h.size (Nat.le_succ _),?_,?_,?_,
    (h.carries.extend he).add_diagonal hd hs hb⟩
  · simpa [hv] using h.present
  · change v.fund + funds xs = _
    rw [h.total,add_comm]
  · simpa [hr] using h.stages
  · exact h.heavy.trans (le_add_of_nonneg_left v.weight_pos.le)
  · exact le_trans (Nat.cast_le.mpr (add_support (cs := tiles xs) hw)) h.gaps

theorem glue (hx : Parents f k t x F xs) (hy : Parents f k q y G ys)
    (ht : x.seg.touches y.seg) (hc : x.compatible y) :
    Parents f k (t+q) (x.glue y) (F+G) (xs++ys) := by
  refine ⟨?_,by rw [funds_append,hx.total,hy.total],by
    rw [List.length_append]; exact Nat.add_le_add hx.size hy.size,?_,?_,?_,?_⟩
  · simpa only [List.forall_mem_append] using And.intro hx.present hy.present
  · simpa only [List.forall_mem_append] using And.intro hx.stages hy.stages
  · rw [weights_append,Nat.cast_add,add_mul]
    exact add_le_add hx.heavy hy.heavy
  · rw [tiles_append,Nat.cast_add,add_mul,add_div]
    apply le_trans (Nat.cast_le.mpr (gaps_append ht _ _))
    rw [Nat.cast_add]
    exact add_le_add hx.gaps hy.gaps
  · rw [tiles_append]
    exact hx.carries.glue hy.carries hc

end Parents

def finish (k t : ℕ) (y : Tile) (F : ℝ) : Stamp :=
  ⟨y,k+1,F - (3*((t:ℝ)-1)+2/5*t)*wave k⟩

theorem Parents.finish_many (h : Parents f k t x F xs) (ht : 2 ≤ t)
    (hq : xs.length ≤ 3*t) : History f (finish k t x F) := by
  obtain ⟨ys,hp,hs⟩ := order_lefts Stamp.tile xs
  have he := h.perm hp
  have hn : t ≤ (tiles ys).length := by simpa [tiles] using he.size
  have hj : Junction k t x ys := by
    refine ⟨by omega,hn,by simpa [tiles,hp.length_eq] using hq,by omega,?_,
      he.stages,he.heavy,⟨he.carries.inside,hs⟩,he.gaps,he.carries.heredity⟩
    intro y hy
    rw [hy,List.length_singleton] at hn
    omega
  have hf : finish k t x F = output x k t ys := by simp only [finish,output,he.total]
  rw [hf]
  exact .node hj (by omega) (fun a ha => (he.present a ha).1)

theorem Parents.many (h : Parents f k t x F xs) (ht : 2 ≤ t)
    (hq : xs.length ≤ 3*t) : Realized f (finish k t x F) :=
  ⟨h.finish_many ht hq,h.rev.finish_many ht (by simpa using hq)⟩

theorem Parents.finish_one (h : Parents f k 1 x F [v]) (he : v.tile.Beneath x)
    (hf : f (k,x)) : History f (finish k 1 x F) := by
  have hj : Junction k 1 x [v] := by
    refine ⟨le_rfl,le_rfl,by simp [tiles],fun _ => rfl,?_,
      h.stages,h.heavy,⟨h.carries.inside,by simp [lefts,tiles]⟩,h.gaps,h.carries.heredity⟩
    intro y hy
    obtain rfl : v.tile = y := List.cons.inj hy |>.1
    exact he
  have hg : finish k 1 x F = output x k 1 [v] := by simp only [finish,output,h.total]
  rw [hg]
  exact .node hj (fun _ => hf) fun a ha => (h.present a ha).1

theorem Parents.one (h : Parents f k 1 x F [v]) (he : v.tile.Beneath x)
    (hf : f (k,x)) (hg : f (k,x.rev)) : Realized f (finish k 1 x F) :=
  ⟨h.finish_one he hf,h.rev.finish_one he.rev hg⟩

end XXZ
