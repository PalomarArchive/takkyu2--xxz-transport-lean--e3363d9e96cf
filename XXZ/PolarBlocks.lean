module

public import XXZ.Modes

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator

namespace Band

variable {L m n i j a : ℕ} {J Δ W u v β M : ℝ} {h : ℕ → ℝ} {X Y : Op L}

/-- Defines the local polarization relative to the leftmost site of the chosen slot. -/
def polar (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (m i j : ℕ) :=
  ∑ k ∈ Ico (j*m) (min L (j*m+m)), ((↑(i*m) : ℝ) - k) • density L J Δ h u v k

def interiorSlot (m i : ℕ) := Set.Ico (i*m+1) (i*m+m-1)

theorem slot_sub : interiorSlot m i ⊆ segment m i := by
  intro z hz
  simp only [interiorSlot,segment,Set.mem_Ico] at *
  omega

theorem slot_disjoint (he : j ≠ i) : Disjoint (zone m j) (interiorSlot m i) := by
  apply Set.disjoint_left.mpr
  intro k h₁ h₂
  simp only [zone,pad,Set.mem_ofPred_eq,interiorSlot,Set.mem_Ico] at h₁ h₂
  rcases lt_or_gt_of_ne he with hj|hj
  · have := Nat.mul_le_mul_right m (show j+1 ≤ i from hj)
    rw [Nat.succ_mul] at this
    omega
  have := Nat.mul_le_mul_right m (show i+1 ≤ j from hj)
  rw [Nat.succ_mul] at this
  omega

theorem polar_local : Local (zone m j) (polar L J Δ h u v m i j) := by
  apply local_sum
  intro k hk
  apply Local.smul
  apply (density_local _ _ _ _ _ _ _).mono
  rw [mem_Ico] at hk
  intro x hx
  simp only [zone,pad,neighborhood,Set.mem_ofPred_eq] at hx ⊢
  omega

theorem polar_le (J Δ : ℝ) (hh : ∀ k, |h k| ≤ W) (L m i j : ℕ) :
    ‖polar L J Δ h u v m i j‖ ≤ (Nat.dist i j + 1:ℝ) * m^2 * magnitude J Δ W u v := by
  have hx := magnitude_nonneg (u := u) (v := v) J Δ ((abs_nonneg _).trans (hh 0))
  apply (norm_sum_le _ _).trans
  have hk (k : ℕ) (h₁ : k ∈ Ico (j*m) (min L (j*m+m))) :
      |(↑(i*m) : ℝ) - k| ≤ (Nat.dist i j + 1:ℝ)*m := by
    rw [mem_Ico] at h₁
    have ha : i*m ≤ k + (Nat.dist i j+1)*m ∧ k ≤ i*m+(Nat.dist i j+1)*m := by
      rcases le_total i j with he|he
      · have := Nat.mul_le_mul_right m he
        rw [Nat.dist_eq_sub_of_le he,Nat.succ_mul,Nat.sub_mul]
        omega
      have := Nat.mul_le_mul_right m he
      rw [Nat.dist_eq_sub_of_le_right he,Nat.succ_mul,Nat.sub_mul]
      omega
    have h₂ : (↑(i*m):ℝ) ≤ k+(Nat.dist i j+1:ℝ)*m ∧
        (k:ℝ) ≤ ↑(i*m)+(Nat.dist i j+1:ℝ)*m := by exact_mod_cast ha
    rw [abs_le]
    constructor <;> linarith [h₂.1,h₂.2]
  apply (sum_le_sum (fun k h₁ => smul_le (hk k h₁) (norm_density J Δ _ _ (hh k)))).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  refine le_trans (b := (m:ℝ)*(((Nat.dist i j:ℝ)+1)*m*magnitude J Δ W u v)) ?_ (by apply le_of_eq; ring)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show min L (j*m+m)-j*m ≤ m by omega))
    (by positivity)

theorem slot_sum {G : Type} [AddCommMonoid G] (f : ℕ → G) (m n L : ℕ) :
    ∑ j ∈ range n, ∑ k ∈ Ico (j*m) (min L (j*m+m)), f k =
    ∑ k ∈ range (min L (n*m)), f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih,Nat.succ_mul]
    by_cases he : n*m ≤ L
    · rw [min_eq_right he,sum_range_add_sum_Ico _ (by omega : n*m ≤ min L (n*m+m))]
    rw [min_eq_left (by omega : L ≤ n*m),min_eq_left (by omega : L ≤ n*m+m),
      Ico_eq_empty_of_le (by omega : L ≤ n*m),sum_empty,add_zero]

theorem polar_total (J Δ u v : ℝ) (h : ℕ → ℝ) (hm : 0 < m) (i L : ℕ) :
    total (H L J Δ h) (density L J Δ h u v) =
      liouv (H L J Δ h) (∑ j ∈ range L, polar L J Δ h u v m i j) := by
  unfold polar
  rw [slot_sum,min_eq_left (Nat.le_mul_of_pos_right _ hm)]
  simp only [sub_smul,sum_sub_distrib,← Finset.smul_sum,liouv_sub,liouv_smul]
  have he := current_end (L := L) J Δ h u v
  rw [polarization _ _ he]
  rw [current] at he
  rw [he,smul_zero,zero_sub]

theorem cov_pair (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (X Y : Op L) :
    cov J Δ h β X (liouv (H L J Δ h) Y) = cov J Δ h β (liouv (H L J Δ h) X) Y := by
  rw [cov,cov,covariance_sym _ _ _ (liouv _ X),mixed_trace _ _ _ _ _
    (basis_right _ _ _) (mean_liouv _ _ _ _ _),mixed_trace _ _ _ _ _
    (basis_right _ _ _) (mean_liouv _ _ _ _ _)]
  simp only [rotate_liouv]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem cov_defect (J Δ : ℝ) (h : ℕ → ℝ) (β r : ℝ) (X Y : Op L) :
    cov J Δ h β (liouv (H L J Δ h) X) Y = r * cov J Δ h β X Y +
      cov J Δ h β (defect (H L J Δ h) r X) Y := by
  rw [cov,cov,cov,defect,covariance_sub]
  have he := covariance_smul (energies L J Δ h) β (basis L J Δ h) X Y r 1
  rw [one_smul,mul_one] at he
  rw [he,add_sub_cancel]

theorem cov_right_sum (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (X : Op L) (Y : ℕ → Op L)
    (n : ℕ) :
    cov J Δ h β X (∑ j ∈ range n, Y j) = ∑ j ∈ range n, cov J Δ h β X (Y j) := by
  simpa only [sum_singleton,cov] using
    covariance_sum (energies L J Δ h) β (basis L J Δ h) ({()} : Finset Unit) (range n)
      (fun _ => X) Y

theorem weighted_root {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable fun d : ℕ => (d+1:ℝ)*r^(Nat.sqrt d) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_eq_abs,abs_of_nonneg hr]
  have hs : Summable (fun k : ℕ => (2*k+1:ℝ)*((k:ℝ)+1)^2*r^k) := by
    have hf := fun k => summable_pow_mul_geometric_of_norm_lt_one k hn
    convert (((hf 3).mul_left 2 |>.add ((hf 2).mul_left 5)).add
      ((hf 1).mul_left 4)).add (hf 0) using 1
    ext k
    ring
  have he (n : ℕ) : (∑ d ∈ range (n^2), (d+1:ℝ)*r^(Nat.sqrt d)) ≤
      ∑ k ∈ range n, (2*k+1:ℝ)*((k:ℝ)+1)^2*r^k := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← sum_range_add_sum_Ico _ (show n^2 ≤ (n+1)^2 from Nat.pow_le_pow_left
        (Nat.le_succ n) _), sum_range_succ _ n]
      apply add_le_add ih
      have he (i : ℕ) (hi : i ∈ Ico (n^2) ((n+1)^2)) :
          (i+1:ℝ)*r^(Nat.sqrt i) ≤ ((n:ℝ)+1)^2*r^n := by
        rw [mem_Ico] at hi
        rw [show Nat.sqrt i = n from le_antisymm
          (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hi.2)) (Nat.le_sqrt'.mpr hi.1)]
        exact mul_le_mul_of_nonneg_right
          (by exact_mod_cast (show i+1 ≤ (n+1)^2 from hi.2)) (by positivity)
      apply (sum_le_sum he).trans_eq
      rw [sum_const,nsmul_eq_mul,Nat.card_Ico,
        show (n+1)^2-n^2=2*n+1 by apply Nat.sub_eq_of_eq_add; ring]
      push_cast
      ring
  apply summable_of_sum_range_le (c := ∑' k : ℕ, (2*k+1:ℝ)*((k:ℝ)+1)^2*r^k)
    (fun _ => by positivity)
  intro n
  exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr
    (by nlinarith : n ≤ (n+1)^2)) (fun _ _ _ => by positivity)).trans
      ((he (n+1)).trans (hs.sum_le_tsum _ (fun _ _ => by positivity)))

def weight (M : ℝ) (d : ℕ) := (d+1:ℝ)*(row M d + envelope M d)

theorem weight_pos (hm : 1 ≤ M) (d : ℕ) : 0 ≤ weight M d :=
  mul_nonneg (by positivity) (add_nonneg (row_nonneg _ _) (envelope_nonneg hm _))

theorem weight_sum (hm : 1 ≤ M) : Summable (weight M) := by
  have hq : 0 < ratio M := by linarith [(ratio_range hm).1]
  have ha := amplitude_one hm
  have he (d : ℕ) : Real.sqrt (ratio M ^ d) = (Real.sqrt (ratio M)) ^ d := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (ratio M)^d),← pow_mul,
      mul_comm d, pow_mul, Real.sq_sqrt hq.le]
  have hl : Real.sqrt (ratio M) < 1 := by nlinarith [Real.sq_sqrt hq.le,(ratio_range hm).2]
  let C := 2*amplitude M/ratio M^3
  convert ((weighted_root (Real.sqrt_nonneg _) hl).mul_left (Real.sqrt C)).add
    ((weighted_root hq.le (ratio_range hm).2).mul_left C) using 1
  ext d
  simp only [weight,row,envelope,Real.sqrt_mul (by positivity : 0 ≤ 2*amplitude M/ratio M^3),
    he,C]
  ring

end Band

end XXZ
