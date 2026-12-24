module

public import XXZ.PairProfile

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {t η e x w u v c : ℝ} {h f : ℕ → ℝ} {n : ℕ}

theorem Doublet.profile (D : Doublet) (hi : Interior D.F n) {z a b : ℝ}
    (hp : D.potential z = fun i => h i - η)
    (hw : Wave (-2*D.t) 0 (D.potential z) D.F.p D.F.q e (D.combination e a b))
    (he : e ∈ windowE) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ProfileWave D.F D.t η h n e (D.combination e a b) := by
  rw [hp] at hw
  exact ⟨hw,he,D.combination_sum he ha hb,D.edge_decay hi he ha hb (Or.inl rfl),
    D.edge_decay hi he ha hb (Or.inr rfl)⟩

theorem Doublet.pair (D : Doublet) (hi : Interior D.F n) (hs : 8 ≤ D.F.sep)
    (hd : D.t*D.x/256 ≤ D.t^D.F.sep) (hc : |D.V D.F.l - c| ≤ 2/1000)
    (ht : TargetLevel u v c) (hu : u^2+v^2=1)
    {z : ℝ} (hz : z ∈ D.scan) (hp : D.potential z = fun i => h i - η)
    (hw : |D.spacing z - D.x| ≤ w/4) :
    Pair D.F D.t η u v D.x w n h := by
  have ha : |D.alpha z| ≤ 1 := by
    rw [abs_of_nonneg (D.alpha_range hz).1]
    linarith only [(D.alpha_range hz).2]
  have hb : |-D.gamma z| ≤ 1 := by
    rw [abs_neg,abs_of_nonneg (D.gamma_range hz).1]
    linarith only [(D.gamma_range hz).2]
  exact ⟨D.high z,D.low z,D.upperVec z,D.lowerVec z,
    D.profile hi hp (D.upper_wave hz) (D.high_mem hz) hb abs_one.le,
    D.profile hi hp (D.lower_wave hz) (D.low_mem hz) abs_one.le ha,
    hw,D.mixed_floor hz hc ht hu,D.dipole_floor hz hs hd 0⟩

/-- Constructs an entire interval of right-well field values yielding a
resonant pair, without measurable selection of operators or eigenvectors. -/
theorem successful_interval (hi : Interior F n) (hs : 8 ≤ F.sep)
    (ht : 0 < t) (ht' : t ≤ 1/100000000) (hη : |η| ≤ 1/1000000)
    (hx : 0 < x) (hx' : x ≤ 1/10000) (hw : w ≤ x/4)
    (hu : u^2+v^2=1) (hc : TargetLevel u v c)
    (hd : t*x/256 ≤ t^F.sep) (hd' : t^F.sep ≤ x/256)
    (hf : ∀ i, F.free i → h i ∈ Set.Icc (1/20:ℝ) 1)
    (hl : |h F.l - c| ≤ 1/1000) :
    ∃ y : ℝ, ∀ z : ℝ, |z-y| ≤ w/16 →
      z ∈ Set.Icc (-1:ℝ) 1 ∧ Pair F t η u v x w n (Function.update h F.r z) := by
  let V := fun i => h i - η
  have he := abs_le.mp hη
  have hm : Medium F t V := by
    refine ⟨ht,ht',fun i hi' => ?_⟩
    unfold V
    constructor <;> linarith only [he.1,he.2,(hf i hi').1,(hf i hi').2]
  have hh : |V F.l - c| ≤ 2/1000 := by
    unfold V
    rw [abs_le]
    constructor <;> linarith only [he.1,he.2,(abs_le.mp hl).1,(abs_le.mp hl).2]
  have hv : V F.l ∈ Set.Icc (-995/1000:ℝ) (-971/1000) := by
    constructor <;> linarith only [hc.1.1,hc.1.2,(abs_le.mp hh).1,(abs_le.mp hh).2]
  obtain ⟨o,ho,heq⟩ := hm.center hv
  let D : Doublet := ⟨F,t,V,o,x,hm,ho,heq,hx,hx',hd'⟩
  obtain ⟨z₀,h₀⟩ := D.tuned hw
  refine ⟨D.rightValue z₀ + η,fun z hz => ?_⟩
  let a := z₀ + (z-(D.rightValue z₀+η))
  have ha : |a-z₀| ≤ w/16 := by simpa [a] using hz
  have hb : D.rightValue a + η = z := by unfold a Doublet.rightValue; ring
  obtain ⟨h₁,h₂⟩ := h₀ a ha
  refine ⟨hb ▸ D.right_in h₁ hη,D.pair hi hs hd hh hc hu h₁ ?_ h₂⟩
  funext i
  by_cases hR : i = F.r
  · subst i
    rw [Function.update_self,Doublet.potential,ite_eq_left (show F.r = D.F.r from rfl)]
    linarith only [hb]
  rw [Function.update_of_ne hR,Doublet.potential,ite_eq_right (show i ≠ D.F.r from hR)]

end Band

end XXZ
