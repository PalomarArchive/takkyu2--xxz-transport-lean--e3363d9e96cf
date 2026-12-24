module

public import XXZ.Differences

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Classical

namespace Rect

variable {α β : Type*}

/-- Indexed list of items paired with integer counts `p` and `q` of newly added
bonds on the left and right. -/
structure Grid (α : Type*) where
  items : List α
  p : α → ℕ
  q : α → ℕ

namespace Grid
variable (s : Grid α) (r : α → ℝ)

def box (a b : ℕ) :=
  (s.items.map (fun i => if s.p i ≤ a ∧ s.q i ≤ b then r i else 0)).sum

def atPoint (a b : ℕ) :=
  (s.items.map (fun i => if s.p i = a ∧ s.q i = b then r i else 0)).sum

def sideL (a b : ℕ) :=
  (s.items.map (fun i => if s.p i = a ∧ s.q i < b then r i else 0)).sum

def sideR (a b : ℕ) :=
  (s.items.map (fun i => if s.p i < a ∧ s.q i = b then r i else 0)).sum

def pairs : Grid (α × α) where
  items := s.items.flatMap fun i => s.items.map (i,·)
  p z := s.p z.1
  q z := s.q z.2

abbrev cross (i j : α) := s.p j < s.p i ∧ s.q i < s.q j
def two (z : α × α) := if s.cross z.1 z.2 then r z.1*r z.2 else 0

theorem origin : s.box r 0 0 = s.atPoint r 0 0 := by
  simp [box,atPoint]

theorem left (a b : ℕ) :
    s.box r (a+1) b - s.box r a b = s.sideL r (a+1) (b+1) := by
  obtain ⟨is,p,q⟩ := s
  unfold box sideL
  simp only
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,add_sub_add_comm,ih]
    congr 1
    split_ifs <;> first | omega | ring

theorem right (a b : ℕ) :
    s.box r a (b+1) - s.box r a b = s.sideR r (a+1) (b+1) := by
  obtain ⟨is,p,q⟩ := s
  unfold box sideR
  simp only
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,add_sub_add_comm,ih]
    congr 1
    split_ifs <;> first | omega | ring

theorem left0 (a : ℕ) :
    s.box r (a+1) 0 - s.box r a 0 = s.atPoint r (a+1) 0 := by
  rw [left]
  simp [sideL,atPoint]

theorem right0 (b : ℕ) :
    s.box r 0 (b+1) - s.box r 0 b = s.atPoint r 0 (b+1) := by
  rw [right]
  simp [sideR,atPoint]

theorem mixed (a b : ℕ) :
    s.box r (a+1) (b+1) - s.box r (a+1) b - s.box r a (b+1) + s.box r a b =
      s.atPoint r (a+1) (b+1) := by
  rw [sub_add, right, right]
  obtain ⟨is,p,q⟩ := s
  unfold sideR atPoint
  simp only
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,add_sub_add_comm,ih]
    congr 1
    split_ifs <;> first | omega | ring

theorem weighted (u : ℕ → ℕ → ℝ) (a b : ℕ) :
    s.atPoint (fun i => r i * u (s.p i) (s.q i)) a b = s.atPoint r a b * u a b := by
  obtain ⟨is,p,q⟩ := s
  unfold atPoint
  simp only
  induction is with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,ih]
    congr 1
    split
    · rename_i h
      rw [h.1,h.2]
    rw [zero_mul]

theorem complete {a b : ℕ} (ha : ∀ i ∈ s.items, s.p i ≤ a) (hb : ∀ i ∈ s.items, s.q i ≤ b) :
    s.box r a b = (s.items.map r).sum := by
  exact congrArg List.sum (List.map_congr_left fun i hi => ite_eq_left ⟨ha i hi,hb i hi⟩)

theorem pair_complete {a b : ℕ} (ha : ∀ i ∈ s.items, s.p i ≤ a) (hb : ∀ i ∈ s.items, s.q i ≤ b)
    (f : α × α → ℝ) : s.pairs.box f a b = (s.pairs.items.map f).sum := by
  apply complete <;> intro z hz <;>
    obtain ⟨i,hi,hz⟩ := List.mem_flatMap.mp hz <;>
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  · exact ha _ hi
  exact hb _ hj

end Grid

theorem sum_left (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map fun i => f i*c).sum = (xs.map f).sum*c := by
  induction xs <;> simp_all [add_mul]

theorem sum_right (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map fun i => c*f i).sum = c*(xs.map f).sum := by
  induction xs <;> simp_all [mul_add]

theorem pair_sum (xs : List α) (ys : List β) (f : α × β → ℝ) :
    ((xs.flatMap fun i => ys.map (i,·)).map f).sum =
      (xs.map fun i => (ys.map fun j => f (i,j)).sum).sum := by
  induction xs <;> simp_all [List.sum_append,Function.comp_def]

theorem pair_mul (xs : List α) (ys : List β) (f : α → ℝ) (g : β → ℝ) :
    ((xs.flatMap fun i => ys.map (i,·)).map (fun z => f z.1*g z.2)).sum =
      (xs.map f).sum*(ys.map g).sum := by
  rw [pair_sum]
  simp only [sum_right,sum_left]

namespace Grid

variable (s : Grid α) (r : α → ℝ)

theorem pair_if (a b p q u v : ℕ) (x y : ℝ) :
    (if p = a ∧ v = b then if u < p ∧ q < v then x*y else 0 else 0) =
    (if p = a ∧ q < b then x else 0) * (if u < a ∧ v = b then y else 0) := by
  split_ifs <;> first | omega | ring

theorem pair_point (a b : ℕ) :
    s.pairs.atPoint (s.two r) a b = s.sideL r a b * s.sideR r a b := by
  rw [sideL,sideR,← pair_mul]
  refine congrArg List.sum (List.map_congr_left ?_)
  rintro ⟨i,j⟩ _
  exact pair_if a b (s.p i) (s.q i) (s.p j) (s.q j) (r i) (r j)

theorem pair_side (a b : ℕ) (h : a = 0 ∨ b = 0) :
    s.pairs.atPoint (s.two r) a b = 0 := by
  rw [pair_point]
  rcases h with rfl|rfl <;> simp [sideL,sideR]

end Grid

end Rect

end XXZ
