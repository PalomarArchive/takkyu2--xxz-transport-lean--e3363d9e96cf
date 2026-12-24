module

public import XXZ.Band

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
namespace Band

variable {L m n i j a b : ℕ} {E : Config L → ℝ} {U X : Op L}
variable {J Δ W β u v D M q δ y x w : ℝ} {h : ℕ → ℝ}

def segment (m i : ℕ) := Set.Ico (i*m) (i*m+m)

theorem separate (he : i ≠ j) : Disjoint (segment m i) (segment m j) := by
  apply Set.disjoint_left.mpr
  intro k hi hj
  rcases lt_or_gt_of_ne he with h|h
  · have := Nat.mul_le_mul_right m (show i+1 ≤ j from h)
    rw [Nat.succ_mul] at this
    exact not_lt_of_ge (this.trans hj.1) hi.2
  have := Nat.mul_le_mul_right m (show j+1 ≤ i from h)
  rw [Nat.succ_mul] at this
  exact not_lt_of_ge (this.trans hi.1) hj.2

theorem padded : segment m i ⊆ zone m i := by
  intro k hk
  exact ⟨hk.1.trans (Nat.le_succ _),hk.2.le⟩

theorem local_residual (J Δ : ℝ) (h : ℕ → ℝ) (hab : a < b) (hb : b ≤ L)
    (hx : Local (Set.Ico a b) X) (r : ℝ) :
    Local (pad a b) (liouv (H L J Δ h) X - r • X) := by
  have hs : Set.Ico a b ⊆ pad a b := fun _ hi => ⟨hi.1.trans (Nat.le_succ _),hi.2.le⟩
  rw [outer_split J Δ h hab hb,add_liouv,outer_disjoint J Δ h hb hx,add_zero]
  have hc := hx.mono hs
  refine (Local.comm (((segH_local J Δ h hab).mono hs).add (Local.add (link_local ?_ ?_)
    (link_local ?_ ?_))) hc).sub (hc.smul _) <;> simp [pad] <;> omega

def row (M : ℝ) (d : ℕ) : ℝ := Real.sqrt (envelope M d)
def expense (M : ℝ) := 1 + 2 * ∑' d, row M d

theorem row_nonneg (M : ℝ) (d : ℕ) : 0 ≤ row M d := Real.sqrt_nonneg _

theorem row_summable (hm : 1 ≤ M) : Summable (row M) := by
  have hq : 0 < ratio M := by linarith [(ratio_range hm).1]
  have ha := amplitude_one hm
  have he (d : ℕ) : Real.sqrt (ratio M ^ d) = (Real.sqrt (ratio M)) ^ d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (ratio M)^d),← pow_mul,
      mul_comm d, pow_mul, Real.sq_sqrt hq.le]
  have hl : Real.sqrt (ratio M) < 1 := by
    nlinarith [Real.sq_sqrt hq.le,(ratio_range hm).2]
  unfold row envelope
  simp only [Real.sqrt_mul (by positivity : 0 ≤ 2*amplitude M/ratio M^3),he]
  exact (sqrt_geom_summable (Real.sqrt_nonneg _) hl).mul_left _

theorem expense_pos (M : ℝ) : 0 < expense M := by
  have ht : 0 ≤ ∑' d, row M d := tsum_nonneg (row_nonneg M)
  unfold expense
  positivity

theorem row_bound (hm : 1 ≤ M) (n i : ℕ) :
    (∑ j ∈ range n, (row M (Nat.dist i j) + if i = j then (1:ℝ) else 0)) ≤ expense M := by
  rw [sum_add_distrib,sum_ite_eq]
  have hr := dist_row (row_nonneg M)
    (fun k => (row_summable hm).sum_le_tsum (range k) (fun _ _ => row_nonneg _ _)) n i
  unfold expense
  split <;> linarith

def Quiet (E : Config L → ℝ) (β : ℝ) (U : Op L) (S : Set ℕ) (q : ℝ) (X : Op L) : Prop :=
  ∀ T, Disjoint S T → ∀ A, Local T A → |covariance E β U X A| ≤ q^2 * ‖A‖

theorem root_interpolate {z a b : ℝ} (hz : |z| ≤ a^2) (hz' : |z| ≤ b)
    (ha : 0 ≤ a) : |z| ≤ a * Real.sqrt b := by
  have hb := (abs_nonneg z).trans hz'
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hb,sq]
  exact mul_le_mul hz hz' (abs_nonneg _) (sq_nonneg _)

theorem covariance_smul (E : Config L → ℝ) (β : ℝ) (U A B : Op L) (c d : ℝ) :
    covariance E β U (c • A) (d • B) = c*d*covariance E β U A B := by
  simp only [covariance,transpose_smul,smul_mul_assoc,mul_smul_comm,mean_smul]
  ring

theorem summed (hm : 1 ≤ M) (hcl : Clusters E β U (envelope M)) (hu : U * Uᵀ = 1)
    (hm' : 0 < m) (A : ℕ → Op L) (Q : ℕ → ℝ)
    (ha : ∀ i ∈ range n, Local (segment m i) (A i))
    (hn : ∀ i ∈ range n, ‖A i‖ ≤ 1)
    (hv : ∀ i ∈ range n, variance E β U (A i) ≤ Q i)
    (hq : ∀ i ∈ range n, Quiet E β U (segment m i) (Q i) (A i))
    (c : ℕ → ℝ) (hc : Small c) :
    variance E β U (blend n A c) ≤ expense M * ∑ i ∈ range n, Q i := by
  rw [variance_eq _ _ _ _ hu,blend,covariance_sum,Finset.mul_sum]
  apply sum_le_sum
  intro i hi
  have h0 := (variance_nonneg E β U _).trans (hv i hi)
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (row_bound hm n i) h0)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  rw [covariance_smul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) (hc j)).trans (hc i))).trans
  by_cases h : i = j
  · subst j
    rw [← variance_eq _ _ _ _ hu,abs_of_nonneg (variance_nonneg _ _ _ _),ite_eq_left rfl]
    exact (hv i hi).trans (le_mul_of_one_le_right h0
      (le_add_of_nonneg_left (row_nonneg _ _)))
  rw [ite_eq_right h,add_zero]
  refine root_interpolate ((hq i hi _ (separate h) _ (ha j hj)).trans
    (mul_le_of_le_one_right (sq_nonneg _) (hn j hj))) ?_ h0
  exact (hcl m hm' i j _ _ ((ha i hi).mono padded) ((ha j hj).mono padded)).trans
    ((mul_le_of_le_one_right (mul_nonneg (envelope_nonneg hm _) (norm_nonneg _))
      (hn j hj)).trans (mul_le_of_le_one_right (envelope_nonneg hm _) (hn i hi)))

def currentCost (J Δ W β : ℝ) :=
  1 + 3 * pairCost J Δ W (1/W) (1/W^2) 0 * (2 * ∑' i, envelope (maxFactor J Δ W β) i)

theorem cost_pos (J Δ : ℝ) (hw : 0 < W) (hβ : 0 ≤ β) : 0 < currentCost J Δ W β := by
  have hm := maxFactor_one J Δ hw.le hβ
  have hq : 0 ≤ ∑' i, envelope (maxFactor J Δ W β) i := tsum_nonneg (envelope_nonneg hm)
  have hp := pairCost_nonneg J Δ (1/W) (1/W^2) 0 W
  unfold currentCost
  positivity

theorem probe_bound (J Δ : ℝ) (hw : 0 < W) (hu : u^2+v^2 = 1) :
    magnitude J Δ W (u/W) (v/W^2) ≤ magnitude J Δ W (1/W) (1/W^2) := by
  simp only [magnitude,abs_div,abs_one]
  have := strength_nonneg J Δ hw.le
  obtain ⟨ha,hb⟩ := unit_abs hu
  gcongr

theorem total_le (J Δ : ℝ) (hw : 0 < W) (hh : ∀ i, |h i| ≤ W) (hβ : 0 ≤ β)
    (hu : u^2+v^2 = 1) :
    variance (energies L J Δ h) β (basis L J Δ h)
      (total (H L J Δ h) (density L J Δ h (u/W) (v/W^2))) ≤ currentCost J Δ W β * L := by
  have hm := maxFactor_one J Δ hw.le hβ
  have he := envelope_nonneg hm
  have ht (k) := (envelope_summable hm).sum_le_tsum (range k) (fun i _ => he i)
  have hp : pairCost J Δ W (u/W) (v/W^2) 0 ≤ pairCost J Δ W (1/W) (1/W^2) 0 := by
    have hn := motion_nonneg J Δ W 0
    have hc := coupling_nonneg J Δ
    have hx := magnitude_nonneg (u := u/W) (v := v/W^2) J Δ hw.le
    unfold pairCost
    gcongr
    exact probe_bound _ _ hw hu
  rw [variance_eq _ _ _ _ (basis_right _ _ _),total_cut,covariance_sum]
  conv_rhs => rw [mul_comm,← nsmul_eq_mul,← card_range L,← sum_const]
  apply sum_le_sum
  intro i hi
  have hn := pairCost_nonneg J Δ (1/W) (1/W^2) 0 W
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1))
  apply le_trans _ (mul_le_mul_of_nonneg_left (dist_row he ht L i)
    (by positivity : 0 ≤ 3 * pairCost J Δ W (1/W) (1/W^2) 0))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro j hj
  have hc := kernel_decay J Δ (u/W) (v/W^2) 0 hh (show β ∈ Set.Icc (0:ℝ) β from ⟨hβ,le_rfl⟩)
    (Nat.succ_pos _) (show i+1 ≤ L from mem_range.mp hi) (show j+1 ≤ L from mem_range.mp hj)
  simp [kernel,evolve,heat,Nat.dist_succ_succ] at hc
  exact (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num)) (he _)))

structure Line (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ) (a m : ℕ) (x w y q δ : ℝ)
    (X : Op L) (θ Q z : ℝ) : Prop where
  detune : |θ| ≤ 1
  loc : Local (Set.Ico a (a+m)) X
  norm : ‖X‖ ≤ 1
  mass : q*z ≤ Q
  size : variance (energies L J Δ h) β (basis L J Δ h) X ≤ Q
  far : Quiet (energies L J Δ h) β (basis L J Δ h) (Set.Ico a (a+m)) Q X
  residual : ‖liouv (H L J Δ h) X - (x+w/2*θ) • X‖^2 ≤ δ^2*z
  signal : y*Q ≤ covariance (energies L J Δ h) β (basis L J Δ h) X
    (total (H L J Δ h) (density L J Δ h u v))

theorem blank (L : ℕ) : Line J Δ h β u v a m x w y q δ (0 : Op L) 0 0 0 := by
  refine ⟨by norm_num, local_zero, by simp, by simp, ?_, ?_, by simp, ?_⟩
  · simp [variance,mean,rotate]
  · intro T _ A _
    simp [covariance,mean,rotate]
  simp [covariance,mean,rotate]

end Band

end XXZ
