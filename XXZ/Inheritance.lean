module

public import XXZ.Glue

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

def Tile.turn (x : Tile) (i : ℕ) : ℕ := if x.flip i then 1 else 0
def turns (xs : List Tile) (i : ℕ) := (xs.map fun x => x.turn i).sum

variable {x y z : Tile} {xs ys : List Tile} {i : ℕ}

theorem Tile.turn_zero : x.turn i = 0 ↔ ¬x.flip i := by simp [turn]

theorem Tile.turn_le (x : Tile) (i : ℕ) : x.turn i ≤ usesPoint x i := by
  unfold turn usesPoint
  split
  · rename_i h
    rw [ite_eq_left (flip_mem h)]
  exact Nat.zero_le _

theorem Tile.Beneath.turn (h : x.Beneath y) (i : ℕ) : x.turn i = y.turn i := by
  simp only [Tile.turn,h.flip_iff]

theorem turns_append (xs ys : List Tile) (i : ℕ) :
    turns (xs++ys) i = turns xs i + turns ys i := by simp [turns]

theorem turns_le (xs : List Tile) (i : ℕ) : turns xs i ≤ timesAt xs i := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih => exact Nat.add_le_add (y.turn_le i) ih

theorem turns_member (hx : x ∈ xs) (i : ℕ) :
    x.turn i ≤ turns xs i ∧ turns xs i + usesPoint x i ≤ timesAt xs i + x.turn i := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    change x.turn i ≤ y.turn i + turns ys i ∧
      y.turn i + turns ys i + usesPoint x i ≤ usesPoint y i + timesAt ys i + x.turn i
    rcases List.mem_cons.mp hx with rfl|hx
    · have := turns_le ys i
      omega
    have := y.turn_le i
    have := ih hx
    omega

theorem turns_compact (h : List.Forall₂ Tile.Beneath ys xs) (i : ℕ) :
    turns ys i = turns xs i := by
  induction h with
  | nil => rfl
  | cons h _ ih => exact congrArg₂ (· + ·) (h.turn i) ih

theorem compact_original (h : List.Forall₂ Tile.Beneath ys xs) (hy : y ∈ ys) :
    ∃ z ∈ xs, y.Beneath z := by
  induction h with
  | nil => cases hy
  | @cons a b as bs he h ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨b,List.mem_cons_self,he⟩
    obtain ⟨z,hz,he⟩ := ih hy
    exact ⟨z,List.mem_cons_of_mem _ hz,he⟩

/-- If only one input flips a spin, it dictates the ordered pair. Without
flips, any covering child determines the common diagonal spin. -/
structure Carries (x : Tile) (xs : List Tile) : Prop where
  inside : InsideSpan x.seg xs
  quiet : ∀ i, turns xs i = 0 → ¬x.flip i
  matchBits : ∀ y ∈ xs, ∀ i ∈ y.seg.points, turns xs i = y.turn i → x.bits i = y.bits i

namespace Carries

theorem heredity (h : Carries x xs) : Heredity x xs := by
  intro ys he i hi y hy hb
  obtain ⟨z,hz,hc⟩ := compact_original he hy
  have hg := turns_member hy i
  rw [usesPoint,ite_eq_left hb] at hg
  refine (h.matchBits _ hz _ (hc.1.points hb) ?_).trans (hc.2.1 _ hb)
  rw [← turns_compact he,← hc.turn]
  omega

theorem perm (h : Carries x xs) (hp : ys.Perm xs) : Carries x ys := by
  have he (i) : turns ys i = turns xs i := (hp.map _).sum_eq
  exact ⟨h.inside.perm hp,fun i hi => h.quiet _ ((he _).symm.trans hi),
    fun y hy i hi hb => h.matchBits _ (hp.mem_iff.mp hy) _ hi ((he _).symm.trans hb)⟩

theorem single (h : x.Beneath y) : Carries y [x] := by
  refine ⟨by simpa [InsideSpan] using h.1,?_,?_⟩
  · intro i hi
    simp only [turns,List.map_singleton,List.sum_singleton,Tile.turn_zero] at hi
    exact mt (h.2.2 i) hi
  · intro z hz i hi _
    obtain rfl := List.mem_singleton.mp hz
    exact h.2.1 _ hi

theorem rev (h : Carries x xs) : Carries x.rev (xs.map Tile.rev) := by
  have he (i) : turns (xs.map Tile.rev) i = turns xs i := by
    simp only [turns,List.map_map,Function.comp_def,Tile.turn,Tile.flip_rev]
  refine ⟨?_,fun i hi => mt Tile.flip_rev.mp (h.quiet _ ((he _).symm.trans hi)),?_⟩
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact h.inside y hy
  · intro z hz i hi hn
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    rw [he] at hn
    simp only [Tile.turn,Tile.flip_rev] at hn
    exact congrArg Prod.swap (h.matchBits _ hy _ hi hn)

theorem glue (hx : Carries x xs) (hy : Carries y ys) (h : x.compatible y) :
    Carries (x.glue y) (xs++ys) := by
  constructor
  · intro z hz
    rcases List.mem_append.mp hz with hz|hz
    · exact (Span.env_left _ _).trans (hx.inside z hz)
    exact (Span.env_right _ _).trans (hy.inside z hz)
  · intro i hi
    rw [turns_append] at hi
    exact h.quiet (hx.quiet i (by omega)) (hy.quiet i (by omega))
  · intro z hz i hi he
    rw [turns_append] at he
    rcases List.mem_append.mp hz with hz|hz
    · have := (turns_member hz i).1
      exact (h.left ((hx.inside _ hz).points hi) (hy.quiet i (by omega))).trans
        (hx.matchBits _ hz _ hi (by omega))
    have := (turns_member hz i).1
    exact (h.right (hx.quiet i (by omega)) ((hy.inside _ hz).points hi)).trans
      (hy.matchBits _ hz _ hi (by omega))

theorem add_diagonal (hx : Carries x xs) (hd : y.diagonal) (hs : x.seg.covers y.seg)
    (hb : ∀ i ∈ y.seg.points, ¬x.flip i → x.bits i = y.bits i) :
    Carries x (y::xs) := by
  have he (i) : turns (y::xs) i = turns xs i := by
    change y.turn i + turns xs i = _
    rw [Tile.turn_zero.mpr (hd i),zero_add]
  refine ⟨?_,fun i hi => hx.quiet _ ((he _).symm.trans hi),?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact hs
    exact hx.inside _ hz
  intro z hz i hi hn
  rw [he] at hn
  rcases List.mem_cons.mp hz with rfl|hz
  · exact hb _ hi (hx.quiet _ (hn.trans (Tile.turn_zero.mpr (hd i))))
  exact hx.matchBits _ hz _ hi hn

end Carries

theorem gaps_append (ht : x.seg.touches y.seg) (xs ys : List Tile) :
    #(gaps (x.glue y).seg (xs++ys)) ≤ #(gaps x.seg xs)+#(gaps y.seg ys) := by
  apply le_trans (card_le_card _) (card_union_le _ _)
  intro i hi
  rw [gaps,mem_filter,Tile.glue_seg,ht.bonds,mem_union] at hi
  have he : timesOn (xs++ys) i = timesOn xs i + timesOn ys i := by simp [timesOn]
  rw [he,Nat.add_eq_zero_iff] at hi
  rcases hi with ⟨ha|hb,hx,hy⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨ha,hx⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hb,hy⟩)

theorem gaps_rev (x : Tile) (xs : List Tile) :
    gaps x.rev.seg (xs.map Tile.rev) = gaps x.seg xs := by
  simp only [gaps,Tile.rev_seg,timesOn,List.map_map,Function.comp_def,usesBond]
  rfl

end XXZ
