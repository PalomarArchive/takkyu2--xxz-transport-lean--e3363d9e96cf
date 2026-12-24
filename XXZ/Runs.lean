module

public import XXZ.Sliding

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Classical

/-- Indicator that the next r tests starting at n all fail. -/
def miss (good : ℕ → Prop) (r n : ℕ) : ℝ :=
  if ∀ j < r, ¬ good (n+j) then 1 else 0

def Typical (p : ℝ) (good : ℕ → Prop) : Prop :=
  ∀ r : ℕ, Tendsto (avgUp (miss good r)) atTop (𝓝 ((1-p)^r))

theorem typical_iid {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (s : Set X) (hs : MeasurableSet s) :
    ∀ᵐ h ∂copies μ, Typical (μ.real s) (fun n => h n ∈ s) := by
  unfold Typical
  rw [ae_all_iff]
  intro r
  by_cases hr : r = 0
  · subst r
    refine Eventually.of_forall fun _ => ?_
    rw [pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp [avgUp, miss, hn.ne']
  let t := Set.univ.pi (fun _ : Fin r => sᶜ)
  have ht : MeasurableSet t := MeasurableSet.univ_pi fun _ => hs.compl
  have hp : (Measure.pi (fun _ : Fin r => μ)).real t = (1-μ.real s)^r := by
    have hc : μ.real sᶜ = 1 - μ.real s := by rw [measureReal_compl hs, probReal_univ]
    rw [← hc, measureReal_def, measureReal_def, Measure.pi_pi]
    simp
  let f := t.indicator (1 : (Fin r → X) → ℝ)
  have ha := sliding μ (Nat.pos_of_ne_zero hr) f (measurable_const.indicator ht)
    ((integrable_const (1:ℝ)).indicator ht) (by
      intro z
      simp [f, Set.indicator]
      split <;> norm_num)
  have he (h : ℕ → X) :
      (fun n => f (fun j => h (n+j))) = miss (fun n => h n ∈ s) r := by
    funext n
    have hh : (fun j : Fin r => h (n+j)) ∈ t ↔ ∀ j < r, h (n+j) ∉ s := by
      simp only [t, Set.mem_univ_pi, Set.mem_compl_iff]
      exact ⟨fun a j hj => a ⟨j,hj⟩, fun a j => a _ j.isLt⟩
    simp [f, Set.indicator, hh, miss]
  have hi : (∫ z, f z ∂Measure.pi (fun _ : Fin r => μ)) = (1-μ.real s)^r :=
    (integral_indicator_one ht).trans hp
  rw [hi] at ha
  filter_upwards [ha] with h hh
  rwa [he h] at hh

theorem typical_boxes {W : ℝ} (hw : 0 < W) (m : ℕ) (s : Set (Fin m → ℝ))
    (hs : MeasurableSet s) :
    ∀ᵐ h ∂disorder W, Typical ((boxLaw W m).real s) (fun i => window m (i*m) h ∈ s) := by
  let _ := box_probability hw m
  have hp := typical_iid (boxLaw W m) s hs
  have hm := disjoint_windows hw m 0
  simp only [zero_add] at hm
  unfold copies at hp
  rw [← hm] at hp
  exact ae_of_ae_map (Measurable.aemeasurable (Measurable.of_eval fun _ =>
    Measurable.of_eval fun _ => measurable_pi_apply _)) hp

/-- Capped forward waiting time, including the successful block. -/
def waitLen (good : ℕ → Prop) (R n : ℕ) :=
  ∑ r ∈ range (R+1), miss good r n

/-- Weight transported to candidate cut n, in units of a block. -/
def cutLoad (good : ℕ → Prop) (R n : ℕ) :=
  1 + waitLen good R (n+1) - waitLen good R n

section Identities

variable (good : ℕ → Prop) (R n : ℕ)

@[simp] theorem miss_zero : miss good 0 n = 1 := by simp [miss]

theorem miss_ge : 0 ≤ miss good R n := by unfold miss; split <;> norm_num

theorem miss_le : miss good R n ≤ 1 := by unfold miss; split <;> norm_num

theorem miss_sq : miss good R n ^ 2 = miss good R n := by unfold miss; split <;> norm_num

theorem miss_succ (h : ¬ good n) : miss good (R+1) n = miss good R (n+1) := by
  have e : (∀ j < R+1, ¬ good (n+j)) ↔ ∀ j < R, ¬ good (n+1+j) := by
    constructor
    · intro ht j hj
      rw [show n+1+j = n+(j+1) by omega]
      exact ht _ (by omega)
    · intro ht j hj
      cases j with
      | zero => simpa
      | succ j =>
        rw [show n+j.succ = n+1+j by omega]
        exact ht _ (by omega)
  simp only [miss, e]

theorem wait_ge : 1 ≤ waitLen good R n := by
  rw [waitLen, sum_range_succ', miss_zero]
  exact le_add_of_nonneg_left (sum_nonneg fun r _ => miss_ge _ _ _)

theorem wait_le : waitLen good R n ≤ R+1 := by
  calc
    _ ≤ ∑ _ ∈ range (R+1), (1:ℝ) := sum_le_sum fun i _ => miss_le _ _ _
    _ = _ := by simp

theorem wait_good (h : good n) : waitLen good R n = 1 := by
  rw [waitLen, sum_range_succ', miss_zero]
  have he (i : ℕ) : miss good (i+1) n = 0 := by
    unfold miss
    exact ite_eq_right (fun H => H 0 (Nat.zero_lt_succ _) (by simpa))
  simp [he]

theorem wait_ext (h : ∀ j < R+1, ¬ good (n+j)) :
    waitLen good R n = R + 1 := by
  have he (r : ℕ) (hr : r ∈ range (R+1)) : miss good r n = 1 :=
    ite_eq_left fun j hj => h _ (hj.trans (mem_range.mp hr))
  unfold waitLen
  rw [sum_congr rfl he]
  simp

theorem wait_square : waitLen good R n ^ 2 =
    ∑ i ∈ range (R+1), (2*(i:ℝ)+1) * miss good i n := by
  induction R with
  | zero => simp [waitLen]
  | succ R ih =>
    rw [sum_range_succ, show waitLen good (R+1) n = waitLen good R n +
      miss good (R+1) n from sum_range_succ _ _]
    by_cases h : ∀ j < R+1, ¬ good (n+j)
    · have h1 : miss good (R+1) n = 1 := ite_eq_left h
      rw [h1, ← ih, wait_ext good R n h]
      push_cast
      ring
    · have h0 : miss good (R+1) n = 0 := ite_eq_right h
      simp [h0, ih]

theorem load_fail (h : ¬ good n) : cutLoad good R n = miss good (R+1) n := by
  have e : waitLen good (R+1) n = waitLen good R n + miss good (R+1) n :=
    sum_range_succ _ _
  have f : waitLen good (R+1) n = waitLen good R (n+1) + 1 := by
    rw [waitLen, sum_range_succ', miss_zero]
    simp only [miss_succ good _ n h, waitLen]
  unfold cutLoad
  linarith

theorem load_nonneg : 0 ≤ cutLoad good R n := by
  by_cases h : good n
  · rw [cutLoad, wait_good good R n h]
    linarith [wait_ge good R (n+1)]
  · rw [load_fail good R n h]
    exact miss_ge _ _ _

theorem load_square : cutLoad good R n ^ 2 ≤ 1 + 2 * waitLen good R (n+1) +
    (waitLen good R (n+1)^2 - waitLen good R n^2) := by
  have := mul_nonneg (show 0 ≤ waitLen good R n by linarith [wait_ge good R n])
    (load_nonneg good R n)
  unfold cutLoad at *
  nlinarith

end Identities

theorem wait_limit {p : ℝ} {good : ℕ → Prop} (h : Typical p good)
    (R : ℕ) :
    Tendsto (avgUp (waitLen good R)) atTop (𝓝 (∑ r ∈ range (R+1), (1-p)^r)) := by
  have ht := tendsto_finsetSum (range (R+1)) (f := fun r => avgUp (miss good r))
    (a := fun r => (1-p)^r) (fun r _ => h r)
  apply ht.congr
  intro n
  simp only [avgUp, waitLen, ← Finset.sum_div]
  rw [sum_comm]

theorem wait_sq_limit {p : ℝ} {good : ℕ → Prop} (h : Typical p good) (R : ℕ) :
    Tendsto (avgUp (fun n => waitLen good R n ^ 2)) atTop
      (𝓝 (∑ r ∈ range (R+1), (2*(r:ℝ)+1) * (1-p)^r)) := by
  have ht := tendsto_finsetSum (range (R+1))
    (f := fun (r : ℕ) n => (2*(r:ℝ)+1) * avgUp (miss good r) n)
    (a := fun (r : ℕ) => (2*(r:ℝ)+1)*(1-p)^r) (fun r _ => (h r).const_mul _)
  apply ht.congr
  intro n
  simp only [avgUp, wait_square, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [sum_comm]

theorem wait_moment {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (R : ℕ) :
    (∑ r ∈ range (R+1), (1-p)^r) ≤ 1/p ∧
    (∑ r ∈ range (R+1), (2*(r:ℝ)+1) * (1-p)^r) ≤ 2/p^2 := by
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hp'
  have hq' : 1-p < 1 := by linarith
  have ht := hasSum_geometric_of_lt_one hq hq'
  have hu := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rw [Real.norm_eq_abs, abs_of_nonneg hq]; exact hq' : ‖1-p‖ < 1)
  have h1 := (ht.summable.sum_le_tsum (range (R+1)) (fun i _ => pow_nonneg hq i)).trans_eq
    ht.tsum_eq
  have h2 := (hu.summable.sum_le_tsum (range (R+1)) (fun i _ => by positivity)).trans_eq
    hu.tsum_eq
  rw [sub_sub_cancel, ← one_div] at h1
  rw [sub_sub_cancel] at h2
  refine ⟨h1, ?_⟩
  simp only [add_mul, one_mul, mul_assoc, sum_add_distrib, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 2)) h1).trans ?_
  field_simp
  linarith

end XXZ
