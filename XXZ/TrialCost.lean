module

public import XXZ.Leak
public import XXZ.Weights
public import XXZ.Clustering

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
open Real

variable {N m R : ℕ} {β J Δ W u v c C D : ℝ} {h : ℕ → ℝ} {G : ℕ → Prop}

theorem cuts {G : ℕ → Prop} (hc : 1 ≤ c) (hh : ∀ x, |h x| ≤ W)
    (hu : u^2+v^2 = 1) (hm : 4 ≤ m)
    (hg : ∀ i ∈ range N, G i → ∃ U : Op (N*m),
      Rotation J Δ h (i*m) (i*m+m) (exp (-c)) U) :
    ∃ B : ℕ → Op (N*m), ∀ i ∈ range N,
      AtCut J Δ h u v c (budget J Δ W c) (i*m) m (G i) (B (center m (m/2) i)) := by
  have aux (i : ℕ) (hi : i ∈ range N) : ∃ P : Op (N*m),
      AtCut J Δ h u v c (budget J Δ W c) (i*m) m (G i) P := by
    have e := Nat.mul_le_mul_right m (show i+1 ≤ N from mem_range.mp hi)
    rw [Nat.succ_mul] at e
    exact make_cut hc hh hu hm e (hg i hi)
  choose! P hP using aux
  refine ⟨fun k => P ((k-m/2)/m), ?_⟩
  intro i hi
  simpa [center, Nat.mul_div_cancel _ (by omega : 0 < m)] using hP i hi

variable {L : ℕ} {U : Op L} {E : Config L → ℝ}

theorem VarControl.weighted (hd : VarControl E β U D) (hm : 0 < m)
    (A : ℕ → Op L) (w : ℕ → ℝ) (ha : ∀ i ∈ range N, Local (zone m i) (A i)) :
    variance E β U (∑ i ∈ range N, w i • A i) ≤
      D * ∑ i ∈ range N, w i^2 * ‖A i‖^2 := by
  refine (hd m hm N _ (fun i hi => (ha i hi).smul (w i))).trans_eq ?_
  simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

theorem VarControl.on_sites (hd : VarControl E β U D) (hd' : 0 ≤ D) (hh : ∀ x, |h x| ≤ W)
    (hu : u^2+v^2 = 1) (hC : width J Δ W ≤ C) (age : ℕ → ℝ) :
    variance E β U (∑ x ∈ range L, age x • density L J Δ h u v x) ≤
      D * (C^2 * ∑ x ∈ range L, age x^2) := by
  have hz (i : ℕ) (_ : i ∈ range L) : Local (zone 1 i) (density L J Δ h u v i) := by
    simpa [zone, pad, neighborhood] using density_local L J Δ h u v i
  refine (hd.weighted (by norm_num : 0 < 1) _ age hz).trans
    (mul_le_mul_of_nonneg_left ?_ hd')
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_comm (C^2)]
  have hn := (norm_density (u := u) (v := v) J Δ L i (hh i)).trans
    ((magnitude_le J Δ ((abs_nonneg _).trans (hh i)) hu).trans hC)
  gcongr

variable {B : ℕ → Op (N*m)}

def TrialSites (J Δ : ℝ) (h : ℕ → ℝ) (u v c C : ℝ) (N m : ℕ) (G : ℕ → Prop)
    (B : ℕ → Op (N*m)) : Prop :=
  ∀ i ∈ range N, AtCut J Δ h u v c C (i*m) m (G i) (B (center m (m/2) i))

theorem VarControl.loads {U : Op (N*m)} {E : Config (N*m) → ℝ}
    (hd : VarControl E β U D) (hd' : 0 ≤ D) (hm : 0 < m)
    (A : ℕ → Op (N*m)) (ha : ∀ i ∈ range N, Local (zone m i) (A i))
    {Z : ℝ} (hz : (∑ i ∈ range N, cutLoad G R i ^ 2 * ‖A i‖^2) ≤ Z) :
    variance E β U (∑ i ∈ range N, ((m:ℝ) * cutLoad G R i) • A i) ≤ D * (m^2 * Z) := by
  apply (hd.weighted hm A (fun i => m * cutLoad G R i) ha).trans
  apply mul_le_mul_of_nonneg_left _ hd'
  simpa only [Finset.mul_sum, mul_pow, mul_assoc] using
    mul_le_mul_of_nonneg_left hz (sq_nonneg (m:ℝ))

theorem TrialSites.trial_le {U : Op (N*m)} {E : Config (N*m) → ℝ}
    (ht : TrialSites J Δ h u v c C N m G B) (hd : VarControl E β U D) (hd' : 0 ≤ D)
    (hh : ∀ x, |h x| ≤ W) (hu : u^2+v^2 = 1) (hC : width J Δ W ≤ C) (hm : 4 ≤ m) (R : ℕ) :
    variance E β U (trial (density (N*m) J Δ h u v) B (forward m (m/2) G R)) ≤
      2 * (D * ((m:ℝ)^2 * ((C*m)^2 * ∑ i ∈ range N, cutLoad G R i^2))) +
      2 * (D * (C^2 * (2 * (m:ℝ)^3 * ∑ i ∈ range (N+1), waitLen G R i^2))) := by
  rw [trial, sum_sub_distrib, load_apply G R (by omega : 0 < m/2) (by omega)]
  apply (variance_sub _ _ _ _ _).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    (mul_le_mul_of_nonneg_left ((hd.on_sites hd' hh hu hC _).trans ?_) (by norm_num))
  · refine hd.loads hd' (by omega) (fun i => B (center m (m/2) i)) (fun i hi => (ht i hi).loc) ?_
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro i hi
    rw [mul_comm ((C*m)^2)]
    have := (ht i hi).size
    gcongr
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (forward_square (by omega) (by omega) G R N) (sq_nonneg _)) hd'

theorem TrialSites.residual_le {U : Op (N*m)} {E : Config (N*m) → ℝ}
    (ht : TrialSites J Δ h u v c C N m G B) (hd : VarControl E β U D) (hd' : 0 ≤ D)
    (hm : 4 ≤ m) (R : ℕ) :
    variance E β U (remainder (H (N*m) J Δ h) (density (N*m) J Δ h u v) B
      (forward m (m/2) G R)) ≤ D * ((m:ℝ)^2 *
        ((C*m*exp (-c*m/2))^2 * (∑ i ∈ range N, cutLoad G R i ^ 2) +
          C^2 * (∑ i ∈ range N, miss G (R+1) i))) := by
  let A := fun k => current (H (N*m) J Δ h) (density (N*m) J Δ h u v) k -
    liouv (H (N*m) J Δ h) (B k)
  change variance E β U (∑ x ∈ range (N*m), mass _ x • A (x+1)) ≤ _
  rw [load_apply G R (by omega : 0 < m/2) (by omega)]
  refine hd.loads hd' (by omega) (fun i => A (center m (m/2) i))
    (fun i hi => (ht i hi).residual) ?_
  apply residual_cost (sq_nonneg _) (sq_nonneg _)
  · intro i hi hg
    exact pow_le_pow_left₀ (norm_nonneg _) ((ht i hi).ok hg) _
  · intro i hi hg
    exact pow_le_pow_left₀ (norm_nonneg _) ((ht i hi).bad hg) _

end XXZ
