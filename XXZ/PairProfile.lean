module

public import XXZ.Overlap

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {t η e x w u v c : ℝ} {H₀ : ℕ → ℝ} {n : ℕ}

/-- Admissible left-well field value ensuring a probe-direction-uniform
spin-energy coupling lower bound. -/
def TargetLevel (u v c : ℝ) : Prop :=
  c ∈ Set.Icc (-993/1000:ℝ) (-973/1000) ∧ 1/200 ≤ |u+v*c|

theorem target_level (hu : u^2+v^2=1) : ∃ c, TargetLevel u v c := by
  by_cases h : 1/200 ≤ |u+v*(-993/1000)|
  · exact ⟨-993/1000,⟨le_rfl,by norm_num⟩,h⟩
  refine ⟨-973/1000,⟨by norm_num,le_rfl⟩,?_⟩
  by_contra! hh
  have h₁ := abs_lt.mp (not_le.mp h)
  have h₂ := abs_lt.mp hh
  have hv : -1/2 < v ∧ v < 1/2 := by constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have hw : -3/5 < u ∧ u < 3/5 := by constructor <;> linarith only [h₁.1,h₁.2,hv.1,hv.2]
  linarith only [hu,mul_pos (sub_pos.mpr hv.1) (sub_pos.mpr hv.2),
    mul_pos (sub_pos.mpr hw.1) (sub_pos.mpr hw.2)]

structure ProfileWave (F : Wells) (t η : ℝ) (H₀ : ℕ → ℝ) (n : ℕ) (e : ℝ)
    (f : ℕ → ℝ) : Prop extends Wave (-2*t) 0 (fun i => H₀ i - η) F.p F.q e f where
  level : e ∈ windowE
  small : ∑ i ∈ Ico F.p F.q, |f i| ≤ 8
  left : |f F.p| ≤ 2*t^n
  right : |f (F.q-1)| ≤ 2*t^n

def Pair (F : Wells) (t η u v x w : ℝ) (n : ℕ) (H₀ : ℕ → ℝ) : Prop :=
  ∃ e e' : ℝ, ∃ f g : ℕ → ℝ,
    ProfileWave F t η H₀ n e f ∧ ProfileWave F t η H₀ n e' g ∧
    |e-e'-x| ≤ w/4 ∧ 1/500 ≤ |mix u v e e'| ∧
    t*(1/2:ℝ)^F.sep/3072 ≤ |moment F.p F.q 0 f g|

def Interior (F : Wells) (n : ℕ) : Prop := F.p+n ≤ F.l ∧ F.r+n < F.q

namespace Doublet
variable (D : Doublet) {z : ℝ}

theorem edge_decay (hi : Interior D.F n) (he : e ∈ windowE)
    {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {i : ℕ}
    (hx : i = D.F.p ∨ i = D.F.q-1) :
    |D.combination e a b i| ≤ 2*D.t^n := by
  apply (D.combination_decay he ha hb i).trans
  have ht : D.t ≤ 1 := by linarith only [D.med.tiny]
  have := D.F.order
  rcases hi with ⟨hi,hj⟩
  rw [two_mul]
  exact add_le_add (pow_le_pow_of_le_one D.med.pos.le ht (by simp [Nat.dist]; omega))
    (pow_le_pow_of_le_one D.med.pos.le ht (by simp [Nat.dist]; omega))

theorem level_close (hc : |D.V D.F.l-c| ≤ 2/1000) (he : e ∈ D.band) :
    |e-c| ≤ 3/1000 := by
  have h₁ := D.med.transfer_pos D.center_mem D.left_site D.F.l
  have h₂ := D.med.diagonal_bound D.center_mem D.left_site
  have h₃ : 2*D.t^2 ≤ 1/1000000 := by nlinarith only [D.med.pos,D.med.tiny]
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,D.chosen,h₁,h₂,h₃,
    (abs_le.mp hc).1,(abs_le.mp hc).2,D.small]

theorem mixed_floor (hz : z ∈ D.scan) (hc : |D.V D.F.l-c| ≤ 2/1000)
    (ht : TargetLevel u v c) (hu : u^2+v^2=1) :
    1/500 ≤ |mix u v (D.high z) (D.low z)| := by
  have h₁ := abs_le.mp (D.level_close hc (D.below_sub (D.low_spec hz).1))
  have h₂ := abs_le.mp (D.level_close hc (D.above_sub (D.high_spec hz).1))
  have h₃ : |c-(D.high z+D.low z)/2| ≤ 3/1000 := by
    rw [abs_le]
    constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]
  have h₄ : |u+v*c - mix u v (D.high z) (D.low z)| ≤ 3/1000 := by
    rw [mix,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (unit_abs hu).2).trans h₃
  have h₅ := abs_add_le (u+v*c - mix u v (D.high z) (D.low z)) (mix u v (D.high z) (D.low z))
  rw [sub_add_cancel] at h₅
  linarith only [h₄,h₅,ht.2]

theorem right_in (hz : z ∈ D.scan) (hη : |η| ≤ 1/1000000) :
    D.rightValue z + η ∈ Set.Icc (-1:ℝ) 1 := by
  have h₁ := D.med.transfer_pos D.center_mem D.right_site D.F.r
  have h₂ := D.med.diagonal_bound D.center_mem D.right_site
  have h₃ : 2*D.t^2 ≤ 1/1000000 := by nlinarith only [D.med.pos,D.med.tiny]
  unfold rightValue
  constructor <;> linarith only [D.level.1,D.level.2,D.pos,D.small,hz.1,hz.2,h₁,h₂,h₃,
    (abs_le.mp hη).1,(abs_le.mp hη).2]

end Doublet

end Band

end XXZ
