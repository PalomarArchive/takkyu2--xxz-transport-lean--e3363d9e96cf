module

public import XXZ.Harvest

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
namespace Band

variable {L n m : ℕ} {h : ℕ → ℝ} {J Δ β W u v y q P δ x w D : ℝ}

theorem budget {C K l t Q A V B Z R F : ℝ}
    (hc : 0 < C) (hk : 0 < K) (hl : 0 < l) (hp : 0 < P) (hy : 0 < y) (hq : 0 < q)
    (ht : P*l ≤ t) (hm : q*t ≤ Q) (ha : y*Q ≤ A) (hv : V ≤ K*Q)
    (hb : B ≤ C*l) (hz : Z ≤ R*t) (hr : 16*C*R ≤ y^2*q^2*P)
    (he : ∀ a b : ℝ, 0 < b → 2*a*A ≤ a^2*V + l*F + b*B + a^2/b*Z) :
    y^2*q*P/(2*K) ≤ F := by
  let a := y/K
  let b := a*y*q*P/(4*C)
  have hap : 0 < a := by unfold a; positivity
  have hbp : 0 < b := by unfold b; positivity
  have h₁ : a^2*V ≤ a*y*Q :=
    (mul_le_mul_of_nonneg_left hv (sq_nonneg a)).trans_eq (by unfold a; field_simp)
  have h₂ : b*B ≤ a*y*q*t/4 := by
    apply (mul_le_mul_of_nonneg_left hb hbp.le).trans
    refine le_trans (b := a*y*q*(P*l)/4) (le_of_eq ?_) (by gcongr)
    unfold b
    field_simp
  have h₃ : a^2/b*Z ≤ a*y*q*t/4 := by
    have ht' : 0 < t := lt_of_lt_of_le (by positivity) ht
    apply (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ a^2/b)).trans
    rw [← mul_assoc, mul_div_right_comm]
    apply mul_le_mul_of_nonneg_right _ ht'.le
    unfold b
    field_simp
    linarith only [hr]
  have h₄ := mul_le_mul_of_nonneg_left ha hap.le
  have h₅ := mul_le_mul_of_nonneg_left hm (mul_pos hap hy).le
  have h₆ := mul_le_mul_of_nonneg_left ht (mul_pos (mul_pos hap hy) hq).le
  apply le_of_mul_le_mul_left _ hl
  rw [show l * (y^2*q*P/(2*K)) = a*y*q*(P*l)/2 by unfold a; field_simp]
  linarith only [he a b hbp,h₁,h₂,h₃,h₄,h₅,h₆]

theorem blend_signal {E : Config L → ℝ} {U A : Op L} {X : ℕ → Op L} {Q : ℕ → ℝ}
    (hs : ∀ i ∈ range n, y*Q i ≤ covariance E β U (X i) A) :
    y * (∑ i ∈ range n, Q i) ≤ covariance E β U (blend n X 1) A := by
  rw [Finset.mul_sum,blend]
  apply (sum_le_sum hs).trans_eq
  simpa using (covariance_sum E β U (range n) ({()} : Finset Unit) X (fun _ => A)).symm

theorem blend_residual (hd : VarControl (energies L J Δ h) β (basis L J Δ h) D)
    (hd' : 0 < D) (hm : 0 < m) (hl : n*m ≤ L)
    {X : ℕ → Op L} {θ Q z : ℕ → ℝ}
    (ha : ∀ i ∈ range n, Line J Δ h β u v (i*m) m x w y q δ (X i) (θ i) (Q i) (z i))
    (c : ℕ → ℝ) (hc : Small c) :
    variance (energies L J Δ h) β (basis L J Δ h)
      (blend n (fun k => liouv (H L J Δ h) (X k) - (x+w/2*θ k) • X k) c) ≤
      D * (δ^2 * ∑ i ∈ range n, z i) := by
  refine (hd.weighted hm _ c ?_).trans (mul_le_mul_of_nonneg_left ?_ hd'.le)
  · intro i hi
    have he := Nat.mul_le_mul_right m (show i+1 ≤ n from mem_range.mp hi)
    rw [Nat.succ_mul] at he
    exact local_residual J Δ h (by omega) (he.trans hl) (ha i hi).loc _
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have he : c i^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hc i) 2
  exact (mul_le_of_le_one_left (sq_nonneg _) he).trans (ha i hi).residual

theorem finite_bound (hw : 0 < W) (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β)
    (hu : u^2+v^2 = 1) (hm : 0 < m) (hl : n*m ≤ L) (hL : 0 < L)
    (hd : VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * currentCost J Δ W β * (4/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    {X : ℕ → Op L} {θ Q z : ℕ → ℝ}
    (ha : ∀ i ∈ range n,
      Line J Δ h β (u/W) (v/W^2) (i*m) m x w y q δ (X i) (θ i) (Q i) (z i))
    (ht : Small θ) (hz : P*L ≤ ∑ i ∈ range n, z i)
    {f : ℝ → ℝ} (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1) (hi : ∀ e, |e-x| < w → f e = 1) :
    y^2*q*P/(2*expense (maxFactor J Δ W β)) ≤
      ∫ e, f e ∂spectrum J Δ h β (u/W) (v/W^2) L := by
  have hs := summed (maxFactor_one J Δ hw.le hβ)
    (thermal_clusters (L := L) J Δ h β hh ⟨hβ,le_rfl⟩) (basis_right _ _ _) hm X Q
    (n := n) (fun i hi => (ha i hi).loc) (fun i hi => (ha i hi).norm)
    (fun i hi => (ha i hi).size) (fun i hi => (ha i hi).far)
  have hr' := contraction β J Δ h hw' hf hi n X θ ht hs
    (blend_residual hd hd' hm hl ha) 1 (by intro; simp)
  simp only [← mul_assoc] at hr'
  exact budget (cost_pos J Δ hw hβ) (expense_pos _) (by exact_mod_cast hL : 0 < (L:ℝ))
    hp hy hq hz (by rw [Finset.mul_sum]; exact sum_le_sum fun i hi => (ha i hi).mass)
    (blend_signal (n := n) (fun i hi => (ha i hi).signal))
    (hs 1 (by intro; simp)) (total_le J Δ hw hh hβ hu) hr'
    (by simpa only [mul_assoc] using hr)
    (fun a _ hb => current_test β J Δ h hb hf hL (blend n X 1) (u/W) (v/W^2) a)

/-- Slot-level spectral detection hypothesis: on a measurable set of local
field words of positive density, every bounded exterior admits a local
approximate eigen-transition operator without requiring measurable selection. -/
def Often (J Δ W β u v : ℝ) (m : ℕ) (x w y q δ P : ℝ) : Prop :=
  ∃ s : Set (Fields m), MeasurableSet s ∧ 2*P*m ≤ (boxLaw W m).real s ∧
    ∀ h : ℕ → ℝ, (∀ k, |h k| ≤ W) → ∀ a L : ℕ, a+m ≤ L → window m a h ∈ s →
    ∃ (X : Op L) (θ Q : ℝ), Line J Δ h β (u/W) (v/W^2) a m x w y q δ X θ Q 1

theorem limit_bound {N : Family} (hw : 0 < W) (hβ : 0 ≤ β) (hn : Bulk J Δ W N)
    (hu : u^2+v^2 = 1) (hm : 0 < m)
    (hd : ∀ h : ℕ → ℝ, (∀ k, |h k| ≤ W) → ∀ L,
      VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * currentCost J Δ W β * (4/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    (hs : Often J Δ W β u v m x w y q δ P)
    {f : BoundedContinuousFunction ℝ ℝ} (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ e, |e-x| < w → f e = 1) :
    y^2*q*P/(2*expense (maxFactor J Δ W β)) ≤ ∫ e, f e ∂N β (u/W) (v/W^2) := by
  obtain ⟨s,hsm,hsp,hs⟩ := hs
  let _ := disorder_probability hw
  obtain ⟨h,⟨hh,hn'⟩,ht⟩ := ((all_sites hw |>.and hn).and (success_frequency hw s hsm 0)).exists
  have hg := (hn' β hβ (u/W) (v/W^2)).1.2 f
  apply ge_of_tendsto (hg.comp (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hm)
    tendsto_id))
  have hpm : P*m < (boxLaw W m).real s := lt_of_lt_of_le (by
    linarith [mul_pos hp (show 0 < (m:ℝ) by exact_mod_cast hm)]) hsp
  filter_upwards [ht.eventually (lt_mem_nhds hpm), eventually_gt_atTop 0] with n hfreq hn
  let z := fun i => s.indicator (fun _ => (1:ℝ)) (window m (i*m) h)
  have hz : P*(↑(n*m):ℝ) ≤ ∑ i ∈ range n, z i := by
    simp only [zero_add] at hfreq
    have hh' : P*m*n < ∑ i ∈ range n, z i :=
      (lt_div_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).mp hfreq
    rw [Nat.cast_mul,mul_comm (n:ℝ),← mul_assoc]
    exact hh'.le
  have hex (i : ℕ) : ∃ (X : Op (n*m)) (θ Q : ℝ), |θ| ≤ 1 ∧
      (i ∈ range n → Line J Δ h β (u/W) (v/W^2) (i*m) m x w y q δ X θ Q (z i)) := by
    by_cases hin : i ∈ range n
    · have hl := Nat.mul_le_mul_right m (show i+1 ≤ n from mem_range.mp hin)
      rw [Nat.succ_mul] at hl
      by_cases he : window m (i*m) h ∈ s
      · obtain ⟨X,θ,Q,H⟩ := hs h hh _ _ hl he
        exact ⟨X,θ,Q,H.detune,fun _ => by simpa [z,he] using H⟩
      refine ⟨0,0,0,by norm_num,fun _ => ?_⟩
      rw [show z i = 0 from Set.indicator_of_notMem he _]
      exact blank _
    exact ⟨0,0,0,by norm_num,fun hi => (hin hi).elim⟩
  choose X θ Q he using hex
  exact finite_bound hw hh hβ hu hm le_rfl (Nat.mul_pos hn hm) (hd h hh _) hd' hp hy hq hw'
    hr (X := X) (θ := θ) (Q := Q) (fun i hi => (he i).2 hi) (fun i => (he i).1) hz hf hi

def shade (x w e : ℝ) := min 1 (max 0 (2 - |e-x|/w))

theorem shade_range (x w e : ℝ) : shade x w e ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem shade_one (x : ℝ) (hw : 0 < w) (e : ℝ) (he : |e-x| < w) : shade x w e = 1 :=
  min_eq_left ((le_of_lt (by linarith [(div_lt_one hw).mpr he] : 1 < 2 - |e-x|/w)).trans
    (le_max_right _ _))

def bump (x w : ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨shade x w,by unfold shade; fun_prop⟩ 1 (by
    intro a b
    change dist (shade x w a) (shade x w b) ≤ 1
    rw [Real.dist_eq,abs_le]
    have ha := shade_range x w a
    have hb := shade_range x w b
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2])

theorem km_floor (hw : 0 < W) (β : ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ e ∈ Set.Icc (-2*W) (2*W), r ≤ km β e := by
  obtain ⟨e,_,he⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -2*W ≤ 2*W)) (km_continuous β).continuousOn
  exact ⟨km β e,(km_bounds β e).1,fun _ ht => he ht⟩

theorem optical_bump {N : Family} {r t : ℝ}
    (hw : 0 < W) (hx : x ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) (x/4))
    (hw' : 0 < w) (hwt : 2*w ≤ W*t)
    (hr : 0 < r) (hr' : ∀ e ∈ Set.Icc (-2*W) (2*W), r ≤ km β e)
    [IsFiniteMeasure (N β (u/W) (v/W^2))] :
    r * (∫ e, bump (W*x) w e ∂N β (u/W) (v/W^2)) ≤
      (scaled N W β u v).real (Set.Ioo (x-t) (x+t)) := by
  let μ := N β (u/W) (v/W^2)
  let s := (fun e : ℝ => e/W) ⁻¹' Set.Ioo (x-t) (x+t)
  have hs : MeasurableSet s := measurableSet_Ioo.preimage (by fun_prop)
  let _ := optical_finite β μ
  have he : (scaled N W β u v).real (Set.Ioo (x-t) (x+t)) =
      ∫ e, km β e * s.indicator (fun _ => (1:ℝ)) e ∂μ := by
    rw [← optical_integral,integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,
      scaled,Measure.real_def,Measure.map_apply (by fun_prop) measurableSet_Ioo]
    rfl
  rw [he, ← integral_const_mul]
  apply integral_mono ((bump (W*x) w).integrable (μ := μ) |>.const_mul _) _ _
  · exact (integrable_const (1:ℝ)).indicator hs |>.bdd_mul
      (km_continuous β).aestronglyMeasurable (by
        filter_upwards with e
        rw [Real.norm_eq_abs,abs_of_pos (km_bounds β e).1]
        exact (km_bounds β e).2)
  intro e
  change r * shade (W*x) w e ≤ km β e * s.indicator (fun _ => (1:ℝ)) e
  by_cases h : |e-W*x| < 2*w
  · have h₀ := abs_lt.mp (h.trans_le hwt)
    have h₁ : e ∈ s := ⟨(lt_div_iff₀ hw).mpr (by linarith [h₀.1]),
      (div_lt_iff₀ hw).mpr (by linarith [h₀.2])⟩
    rw [Set.indicator_of_mem h₁,mul_one]
    apply (mul_le_of_le_one_right hr.le (shade_range _ _ _).2).trans
    apply hr'
    have h₂ := mul_le_mul_of_nonneg_left ht.2 hw.le
    constructor <;> nlinarith [mul_pos hw hx.1,mul_lt_mul_of_pos_left hx.2 hw,h₀.1,h₀.2]
  have h₀ : 2 ≤ |e-W*x|/w := (le_div_iff₀ hw').mpr (le_of_not_gt h)
  rw [shade,max_eq_left (sub_nonpos.mpr h₀),min_eq_right zero_le_one,mul_zero]
  exact mul_nonneg (km_bounds _ _).1.le (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Transfers finite-volume spectral detection to the same bulk optical measure
as the upper bound; here `x` and `t` are dimensionless and `w` is the physical
plateau half-width. -/
theorem reception {N : Family} {r t : ℝ} (hw : 0 < W) (hβ : 0 ≤ β) (hn : Bulk J Δ W N)
    (hu : u^2+v^2 = 1) (hm : 0 < m)
    (hd : ∀ h : ℕ → ℝ, (∀ k, |h k| ≤ W) → ∀ L,
      VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * currentCost J Δ W β * (4/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    (hs : Often J Δ W β u v m (W*x) w y q δ P)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) (x/4)) (hwt : 2*w ≤ W*t)
    (hr₀ : 0 < r) (hr' : ∀ e ∈ Set.Icc (-2*W) (2*W), r ≤ km β e) :
    r*(y^2*q*P/(2*expense (maxFactor J Δ W β))) ≤
      (scaled N W β u v).real (Set.Ioo (x-t) (x+t)) := by
  let _ := disorder_probability hw
  obtain ⟨_,hh⟩ := hn.exists
  let _ := (hh β hβ (u/W) (v/W^2)).1.1
  have hl := limit_bound hw hβ hn hu hm hd hd' hp hy hq hw' hr hs
    (f := bump (W*x) w) (shade_range _ _) (shade_one _ hw')
  exact (mul_le_mul_of_nonneg_left hl hr₀.le).trans (optical_bump hw hx ht hw' hwt hr₀ hr')

end Band

end XXZ
