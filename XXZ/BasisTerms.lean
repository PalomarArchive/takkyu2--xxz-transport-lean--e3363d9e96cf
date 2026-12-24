module

public import XXZ.Remainder
public import XXZ.Pinching

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator Classical

variable {m : ℕ} {I : Span} {s t : Config m} {x : Tile} {A : Op m}

namespace Tile

def readOn (I : Span) (s t : Config m) : Tile :=
  makeTile I (fun i => if h : i.val < m then (s ⟨_,h⟩, t ⟨_,h⟩) else (false,false))

theorem acts_read (h : ∀ i : Fin m, i.val ∉ I.points → s i = t i) :
    (readOn I s t).Acts s t := by
  refine ⟨fun i hi => ?_,h⟩
  change i.val ∈ I.points at hi
  simp only [readOn,makeTile,dite_eq_left hi,dite_eq_left i.isLt]

def sample (A : Op m) (x : Tile) := A (x.row m) (x.col m)

theorem Acts.sample (h : x.Acts s t) (hl : Local (↑x.seg.points : Set ℕ) A) :
    x.sample A = A s t := by
  let z : Config m := fun i => if i.val ∈ x.seg.points then false else s i
  have hz : ∀ i : Fin m, i.val ∈ (↑x.seg.points : Set ℕ) → z i = false :=
    fun i hi => ite_eq_left hi
  have hs : flipSites z s = x.row m := by
    funext i
    by_cases hi : i.val ∈ x.seg.points
    · simp only [flipSites_apply,z,ite_eq_left hi,Bool.false_xor,row,h.on i hi]
    simp only [flipSites_apply,z,ite_eq_right hi,Bool.xor_self,row,x.clear _ hi]
  have ht : flipSites z t = x.col m := by
    funext i
    by_cases hi : i.val ∈ x.seg.points
    · simp only [flipSites_apply,z,ite_eq_left hi,Bool.false_xor,col,h.on i hi]
    simp only [flipSites_apply,z,ite_eq_right hi,h.off i hi,Bool.xor_self,col,x.clear _ hi]
  rw [Tile.sample,← hs,← ht,hl.flip z hz]

theorem neutral_sample (hl : Local (↑x.seg.points : Set ℕ) A) (hc : Commute A (mag m))
    (h : x.sample A ≠ 0) : x.Neutral m := by
  have e := hc.eq
  rw [mag_diag] at e
  change x.mat m * mag m = mag m * x.mat m
  rw [mag_diag]
  ext s t
  rw [mul_diagonal,diagonal_mul]
  by_cases hx : x.Acts s t
  · have he := congrArg (fun B : Op m => B s t) e
    simp only [mul_diagonal,diagonal_mul] at he
    have ha := h
    rw [hx.sample hl] at ha
    rw [mul_comm (A s t)] at he
    rw [hx.entry,one_mul,mul_one]
    exact mul_right_cancel₀ ha he
  rw [mat_zero hx,zero_mul,mul_zero]

end Tile

def units (m : ℕ) (I : Span) :=
  (alphabet I.left (I.right+1)).filter (fun x => x.Neutral m)

theorem mem_units : x ∈ units m I ↔ x.seg = I ∧ x.Neutral m := by
  rw [units,mem_filter,mem_alphabet,Nat.add_right_cancel_iff]
  exact and_congr (⟨fun h => Span.ext h.1 h.2,fun h => by rw [h]; exact ⟨rfl,rfl⟩⟩) Iff.rfl

theorem units_card (m : ℕ) (I : Span) : #(units m I) ≤ 4^(I.width+1) := by
  apply (card_filter_le _ _).trans
  have he := I.proper
  rw [Span.width,show I.right-I.left+1 = I.right+1-I.left by omega]
  exact alphabet_card _ _

theorem units_sum (hm : I.right < m) (hl : Local (↑I.points : Set ℕ) A)
    (hc : Commute A (mag m)) :
    ∑ x ∈ units m I, x.sample A • x.mat m = A := by
  ext s t
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul]
  by_cases ha : A s t = 0
  · rw [ha]
    refine sum_eq_zero fun x hx => ?_
    obtain ⟨he,_⟩ := mem_units.mp hx
    by_cases ht : x.Acts s t
    · rw [ht.sample (he.symm ▸ hl),ha,zero_mul]
    rw [Tile.mat_zero ht,mul_zero]
  let y := Tile.readOn I s t
  have hy : y.Acts s t := Tile.acts_read (hl.off _ _ ha)
  have hn : y.Neutral m := Tile.neutral_sample hl hc (by rw [hy.sample hl]; exact ha)
  have he : y ∈ units m I := mem_units.mpr ⟨rfl,hn⟩
  rw [sum_eq_single_of_mem y he,hy.sample hl,hy.entry,mul_one]
  intro x hx hne
  have hi := (mem_units.mp hx).1
  rw [Tile.mat_zero (show ¬ x.Acts s t from fun h =>
    hne (h.equality hy (by rw [Tile.fits,hi]; exact hm) hi)),mul_zero]

end XXZ
