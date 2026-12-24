module

public import XXZ.Rectangles

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

namespace Rect

abbrev Profile := ℕ → ℕ → ℝ

def linear (d : ℝ) (D : Profile) : Profile
  | 0, 0 => 0
  | a+1, 0 => qOne d (D a 0) (D (a+1) 0)
  | 0, b+1 => qOne d (D 0 b) (D 0 (b+1))
  | a+1, b+1 => qCorner d (D a b) (D (a+1) b) (D a (b+1)) (D (a+1) (b+1))

def quadratic (d : ℝ) (D : Profile) : Profile
  | 0, _ => 0
  | _+1, 0 => 0
  | a+1, b+1 => qPair d (D a b) (D (a+1) b) (D a (b+1))

variable {α : Type*}

namespace Grid
variable (s : Grid α) (r : α → ℝ) (d e : ℝ)

def energy (a b : ℕ) := e + s.box r a b

def single (i : α) := r i * linear d (s.energy r e) (s.p i) (s.q i)

def double (z : α × α) := s.two r z * quadratic d (s.energy r e) (s.p z.1) (s.q z.2)

def partialInv (a b : ℕ) := safeInv d (s.energy r e 0 0) +
  s.box (s.single r d e) a b + s.pairs.box (s.double r d e) a b

theorem single_point (a b : ℕ) :
    s.atPoint (s.single r d e) a b =
    s.atPoint r a b * linear d (s.energy r e) a b := s.weighted _ _ _ _

theorem double_point (a b : ℕ) :
    s.pairs.atPoint (s.double r d e) a b =
    (s.sideL r a b * s.sideR r a b) * quadratic d (s.energy r e) a b := by
  rw [← pair_point]
  exact s.pairs.weighted _ _ _ _

theorem start :
    s.partialInv r d e 0 0 = safeInv d (s.energy r e 0 0) := by
  rw [partialInv,origin,origin,single_point,double_point]
  simp [linear,quadratic]


theorem start_left (a : ℕ) :
    s.partialInv r d e (a+1) 0 - s.partialInv r d e a 0 =
      (s.energy r e (a+1) 0 - s.energy r e a 0) *
      qOne d (s.energy r e a 0) (s.energy r e (a+1) 0) := by
  rw [partialInv,partialInv,add_sub_add_comm,add_sub_add_left_eq_sub,left0,left0,
    single_point,double_point,linear,quadratic,mul_zero,add_zero]
  simp only [energy,add_sub_add_left_eq_sub,left0]

theorem start_right (b : ℕ) :
    s.partialInv r d e 0 (b+1) - s.partialInv r d e 0 b =
      (s.energy r e 0 (b+1) - s.energy r e 0 b) *
      qOne d (s.energy r e 0 b) (s.energy r e 0 (b+1)) := by
  rw [partialInv,partialInv,add_sub_add_comm,add_sub_add_left_eq_sub,right0,right0,
    single_point,double_point,linear,quadratic,mul_zero,add_zero]
  simp only [energy,add_sub_add_left_eq_sub,right0]

theorem interior (a b : ℕ) :
    let D := s.energy r e
    let G := s.partialInv r d e
    G (a+1) (b+1) - G (a+1) b - G a (b+1) + G a b =
      (D (a+1) (b+1) - D (a+1) b - D a (b+1) + D a b) *
        qCorner d (D a b) (D (a+1) b) (D a (b+1)) (D (a+1) (b+1)) +
      (D (a+1) b - D a b) * (D a (b+1) - D a b) * qPair d (D a b) (D (a+1) b) (D a (b+1)) := by
  intro D G
  have h₁ : D (a+1) b - D a b = s.sideL r (a+1) (b+1) := by
    unfold D energy
    rw [add_sub_add_left_eq_sub,left]
  have h₂ : D a (b+1) - D a b = s.sideR r (a+1) (b+1) := by
    unfold D energy
    rw [add_sub_add_left_eq_sub,right]
  have h₃ : D (a+1) (b+1) - D (a+1) b - D a (b+1) + D a b =
      s.atPoint r (a+1) (b+1) := by
    unfold D energy
    rw [← mixed]
    abel
  have ha := s.mixed (s.single r d e) a b
  have hb := s.pairs.mixed (s.double r d e) a b
  rw [single_point,linear] at ha
  rw [double_point,quadratic] at hb
  rw [h₃,h₁,h₂]
  unfold G D partialInv
  rw [← ha,← hb]
  abel


variable {d e r s}

theorem expand (hd : 0 < d)
    (hn : ∀ a b, NearGap d (s.energy r e 0 0) (s.energy r e a b)) (a b : ℕ) :
    switch d (s.energy r e 0 0) * safeInv d (s.energy r e a b) =
    switch d (s.energy r e 0 0) * s.partialInv r d e a b := by
  induction a generalizing b with
  | zero =>
    induction b with
    | zero => rw [start]
    | succ b ih =>
      have he := NearGap.first (hn 0 b) (hn 0 (b+1)) hd
      rw [← start_right] at he
      linear_combination he + ih
  | succ a ih =>
    induction b with
    | zero =>
      have he := NearGap.first (hn a 0) (hn (a+1) 0) hd
      rw [← start_left] at he
      linear_combination he + ih 0
    | succ b hi =>
      have he := NearGap.second (hn a b) (hn (a+1) b) (hn a (b+1)) (hn (a+1) (b+1)) hd
      rw [← interior] at he
      linear_combination he + hi + ih (b+1) - ih b

theorem inverse {n : ℕ} (hd : 0 < d)
    (hn : ∀ a b, NearGap d (s.energy r e 0 0) (s.energy r e a b))
    (ha : ∀ i ∈ s.items, s.p i ≤ n) (hb : ∀ i ∈ s.items, s.q i ≤ n) :
    switch d (s.energy r e 0 0) * safeInv d (e+(s.items.map r).sum) =
    switch d (s.energy r e 0 0) * (safeInv d (s.energy r e 0 0) +
      (s.items.map (s.single r d e)).sum + (s.pairs.items.map (s.double r d e)).sum) := by
  have he := expand hd hn n n
  have hD : s.energy r e n n = e + (s.items.map r).sum := by rw [energy,complete _ _ ha hb]
  rwa [hD,partialInv,complete _ _ ha hb,pair_complete _ ha hb] at he

end Grid

end Rect

end XXZ
