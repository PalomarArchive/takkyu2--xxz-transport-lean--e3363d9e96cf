module

public import XXZ.LorentzTest

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L m n : ℕ} {h : ℕ → ℝ} {J Δ β W u v y q P δ x w D C : ℝ}

theorem paid_finite (hw : 0 < W) (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β)
    (hm : 0 < m) (hl : n*m ≤ L) (hL : 0 < L)
    (hd : VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * C * (20/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    (hx : 0 < x) (hsx : w ≤ x) (hc : 0 < C)
    (hpL : F (spectrum J Δ h β (u/W) (v/W^2) L) x ≤ C)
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
  have hr' := pay_contraction β J Δ h hx hw' hsx hf hi n X θ ht hs
    (blend_residual hd hd' hm hl ha)
  simp only [← mul_assoc] at hr'
  exact budget hc (expense_pos _) (by exact_mod_cast hL : 0 < (L:ℝ))
    hp hy hq hz (by rw [Finset.mul_sum]; exact sum_le_sum fun i hi => (ha i hi).mass)
    (blend_signal (n := n) (fun i hi => (ha i hi).signal))
    (hs 1 (by intro; simp)) (by rw [mul_comm C]; exact mul_le_mul_of_nonneg_left hpL (Nat.cast_nonneg _)) hr'
    (by simpa only [mul_assoc] using hr)
    (fun a _ hb => pay_test _ _ _ hx hb hf (basis_right _ _ _) hL (blend n X 1) _ (by
      intro i
      rw [total_liouv,rotate_liouv,sub_self,zero_mul]) a)

theorem paid_limit {N : Family} (hw : 0 < W) (hβ : 0 ≤ β) (hn : Bulk J Δ W N)
    (hm : 0 < m)
    (hd : ∀ h : ℕ → ℝ, (∀ k, |h k| ≤ W) → ∀ L,
      VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * C * (20/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    (hx : 0 < x) (hsx : w ≤ x) (hc : 0 < C)
    (hut : F (N β (u/W) (v/W^2)) x < C)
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
  have hfin := ((hn' β hβ (u/W) (v/W^2)).1.lorentz hx).comp
    (tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_right i hm) tendsto_id)
  filter_upwards [ht.eventually (lt_mem_nhds hpm), eventually_gt_atTop 0,
    hfin.eventually (gt_mem_nhds hut)] with n hfreq hn hpaid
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
  exact paid_finite hw hh hβ hm le_rfl (Nat.mul_pos hn hm) (hd h hh _) hd' hp hy hq hw'
    hr hx hsx hc (le_of_lt hpaid) (X := X) (θ := θ) (Q := Q) (fun i hi => (he i).2 hi) (fun i => (he i).1) hz hf hi

/-- Transfers finite-volume reciprocal-Lorentz detection to the same bulk
optical measure as the upper bound; here `x` and `t` are dimensionless and `w`
is the physical plateau half-width. -/
theorem paid_reception {N : Family} {r t : ℝ} (hw : 0 < W) (hβ : 0 ≤ β) (hn : Bulk J Δ W N)
    (hm : 0 < m)
    (hd : ∀ h : ℕ → ℝ, (∀ k, |h k| ≤ W) → ∀ L,
      VarControl (energies L J Δ h) β (basis L J Δ h) D) (hd' : 0 < D)
    (hp : 0 < P) (hy : 0 < y) (hq : 0 < q) (hw' : 0 < w)
    (hr : 16 * C * (20/w^2 * (D * δ^2)) ≤ y^2*q^2*P)
    (hc : 0 < C) (hut : F (N β (u/W) (v/W^2)) (W*x) < C)
    (hs : Often J Δ W β u v m (W*x) w y q δ P)
    (hx : x ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ Set.Ioc (0:ℝ) (x/4)) (hwt : 2*w ≤ W*t)
    (hr₀ : 0 < r) (hr' : ∀ e ∈ Set.Icc (-2*W) (2*W), r ≤ km β e) :
    r*(y^2*q*P/(2*expense (maxFactor J Δ W β))) ≤
      (scaled N W β u v).real (Set.Ioo (x-t) (x+t)) := by
  let _ := disorder_probability hw
  obtain ⟨_,hh⟩ := hn.exists
  let _ := (hh β hβ (u/W) (v/W^2)).1.1
  have hsx : w ≤ W*x := by nlinarith [mul_pos hw hx.1,mul_le_mul_of_nonneg_left ht.2 hw.le]
  have hl := paid_limit hw hβ hn hm hd hd' hp hy hq hw' hr (mul_pos hw hx.1) hsx hc hut hs
    (f := bump (W*x) w) (shade_range _ _) (shade_one _ hw')
  exact (mul_le_mul_of_nonneg_left hl hr₀.le).trans (optical_bump hw hx ht hw' hwt hr₀ hr')

end Band

end XXZ
