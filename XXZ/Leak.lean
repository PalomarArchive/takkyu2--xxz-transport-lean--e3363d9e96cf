module

public import XXZ.Block

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
open Real

/-- Local diagonalization data on an isolated block `[a, b)`. -/
structure Rotation (J Δ : ℝ) (h : ℕ → ℝ) (a b : ℕ) (ρ : ℝ) {L : ℕ} (U : Op L) : Prop where
  loc : Local (Set.Ico a b) U
  orth : Uᵀ * U = 1
  inv : U * Uᵀ = 1
  energy : pinch (rotate U (segH L J Δ h a b)) = rotate U (segH L J Δ h a b)
  spin : pinch (rotate U (segM L a b)) = rotate U (segM L a b)
  fwd : Spreads a b ρ U
  rev : Spreads a b ρ Uᵀ

variable {L a b k m : ℕ} {ρ J Δ W u v : ℝ} {h : ℕ → ℝ} {U : Op L}

theorem Rotation.fixes (hr : Rotation J Δ h a b ρ U) (u v : ℝ) :
    dephase U (charge L J Δ h u v a b) = charge L J Δ h u v a b := by
  have sc (A : Op L) (c : ℝ) : pinch (c • A) = c • pinch A := by
    ext i j
    by_cases e : i = j <;> simp [pinch,e]
  apply dephase_fixed hr.inv
  simp only [charge, rotate_add, pinch_add, rotate_smul, sc, hr.spin, hr.energy]

theorem Rotation.conserves (hr : Rotation J Δ h a b ρ U) (A : Op L) :
    liouv (segH L J Δ h a b) (dephase U A) = 0 := by
  conv_lhs => arg 1; rw [← dephase_fixed hr.inv hr.energy]
  exact sub_eq_zero.mpr (dephase_commute hr.orth _ _).eq

theorem geom_bound (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2) (n : ℕ) :
    ∑ i ∈ range n, ρ^i ≤ 2 := by
  have hg := hasSum_geometric_of_lt_one hp (show ρ < 1 by linarith)
  refine (hg.summable.sum_le_tsum _ (fun i _ => pow_nonneg hp i)).trans ?_
  rw [hg.tsum_eq, inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-ρ)]
  linarith

theorem geom_left (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2) (ha : a < k) (hb : k < b) :
    ∑ i ∈ Ico a k, ρ^(b-2-i) ≤ 2 * ρ^(b-k-1) := by
  rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
  calc
    _ = ∑ i ∈ range (k-a), ρ^i * ρ^(b-k-1) := by
      apply sum_congr rfl
      intro i hi
      rw [mem_range] at hi
      rw [← pow_add]
      congr 1
      omega
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_bound hp hp' _) (pow_nonneg hp _)

theorem geom_right (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2) (ha : a < k) :
    ∑ i ∈ Ico k b, ρ^(i-a-1) ≤ 2 * ρ^(k-a-1) := by
  rw [sum_Ico_eq_sum_range]
  calc
    _ = ∑ i ∈ range (b-k), ρ^i * ρ^(k-a-1) := by
      apply sum_congr rfl
      intro i _
      rw [← pow_add]
      congr 1
      omega
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (geom_bound hp hp' _) (pow_nonneg hp _)

theorem Rotation.sum_edge (hr : Rotation J Δ h a b ρ U) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2)
    (hh : ∀ x, |h x| ≤ W) {w : Finset ℕ} (hw : w ⊆ Ico a b)
    (V : Op L) {T : Set ℕ} (hv : Local T V) (hn : ‖V‖ ≤ coupling J Δ)
    (d : ℕ → ℕ) (hsize : ∀ i ∈ w, d i + 1 ≤ b - a)
    (hd : ∀ i ∈ w, ∀ n < d i, Disjoint (grow a b (i-1) (i+1) n) T) (u v : ℝ) :
    ‖liouv V (dephase U (∑ i ∈ w, internal L J Δ h u v a b i))‖ ≤
      (4 * coupling J Δ * ((b-a:ℕ):ℝ) * magnitude J Δ W u v) * ∑ i ∈ w, ρ^(d i) := by
  rw [dephase_sum, liouv_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i hi
  have e := dephase_edge hr.fwd hr.rev hr.inv hp hp'
    (internal_local J Δ h u v (hw hi)) hv (hd i hi)
  apply e.trans
  have hdim : (d i:ℝ) + 1 ≤ ((b-a:ℕ):ℝ) := by exact_mod_cast hsize i hi
  rw [mul_right_comm _ (ρ ^ d i)]
  have hg := coupling_nonneg J Δ
  have hv' := magnitude_nonneg (u := u) (v := v) J Δ ((abs_nonneg _).trans (hh i))
  gcongr
  exact norm_internal J Δ h u v (hh _)

theorem Rotation.left_edge (hr : Rotation J Δ h a b ρ U) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2)
    (hh : ∀ x, |h x| ≤ W) (ha : a < k) (hb : k < b) (u v : ℝ) :
    ‖liouv (link L J Δ b) (dephase U (leftPart L J Δ h u v a k))‖ ≤
      8 * coupling J Δ * ((b-a:ℕ):ℝ) * magnitude J Δ W u v * ρ^(b-k-1) := by
  rw [internal_left J Δ h u v ha hb]
  have ht : Local (Set.Icc (b-1) b) (link L J Δ b) := link_local (by simp) (by simp)
  have hn := coupling_nonneg J Δ
  have hm := magnitude_nonneg (u := u) (v := v) J Δ ((abs_nonneg _).trans (hh k))
  refine (hr.sum_edge hp hp' hh ?_ _ ht (norm_link _ _ _ _) (fun i => b-2-i) ?_ ?_ u v).trans
    ((mul_le_mul_of_nonneg_left (geom_left hp hp' ha hb) (by positivity)).trans_eq (by ring))
  · intro i; simp only [mem_Ico]; omega
  · intro i hi; rw [mem_Ico] at hi; omega
  · intro i hi n hn
    rw [mem_Ico] at hi
    apply Set.disjoint_left.mpr
    simp only [grow, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    omega

theorem Rotation.right_edge (hr : Rotation J Δ h a b ρ U) (hp : 0 ≤ ρ) (hp' : ρ ≤ 1/2)
    (hh : ∀ x, |h x| ≤ W) (ha : a < k) (hb : k < b) (u v : ℝ) :
    ‖liouv (link L J Δ a) (dephase U (rightPart L J Δ h u v k b))‖ ≤
      8 * coupling J Δ * ((b-a:ℕ):ℝ) * magnitude J Δ W u v * ρ^(k-a-1) := by
  rw [internal_right J Δ h u v ha hb]
  have ht : Local (Set.Icc (a-1) a) (link L J Δ a) := link_local (by simp) (by simp)
  have hn := coupling_nonneg J Δ
  have hm := magnitude_nonneg (u := u) (v := v) J Δ ((abs_nonneg _).trans (hh k))
  refine (hr.sum_edge hp hp' hh ?_ _ ht (norm_link _ _ _ _) (fun i => i-a-1) ?_ ?_ u v).trans
    ((mul_le_mul_of_nonneg_left (geom_right (b := b) hp hp' ha) (by positivity)).trans_eq (by ring))
  · intro i; simp only [mem_Ico]; omega
  · intro i hi; rw [mem_Ico] at hi; omega
  · intro i hi n hn
    rw [mem_Ico] at hi
    apply Set.disjoint_left.mpr
    simp only [grow, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Icc]
    omega

def correction (U : Op L) (Q : Op L) := Q - dephase U Q

theorem Rotation.residue (hr : Rotation J Δ h a b ρ U)
    (ha : a+1 < k) (hb : k+1 < b) (hl : b ≤ L) (u v : ℝ) :
    let P := correction U (leftPart L J Δ h u v a k)
    current (H L J Δ h) (density L J Δ h u v) k - liouv (H L J Δ h) P =
      liouv (link L J Δ b) (dephase U (leftPart L J Δ h u v a k)) -
      liouv (link L J Δ a) (dephase U (rightPart L J Δ h u v k b)) := by
  intro P
  have ha' : a < k := by omega
  have hb' : k < b := by omega
  let Q := leftPart L J Δ h u v a k
  let R := rightPart L J Δ h u v k b
  have hq : Local (Set.Ico a b) Q := left_local J Δ h u v ha' hb'
  have hP : Local (Set.Ico a b) P := hq.sub (hr.loc.dephase hq)
  have hf : dephase U Q + dephase U R = Q + R := by
    rw [← dephase_add]
    unfold Q R
    rw [add_parts J Δ h u v ha'.le hb'.le, hr.fixes]
  obtain ⟨he,eq⟩ := corrected_cut _ _ _ _ Q R _ _ (outer_split J Δ h (ha'.trans hb') hl)
    (hr.conserves Q) hf (outer_disjoint J Δ h hl hP)
  have l₀ : liouv (link L J Δ b) Q = 0 := by
    have hQL : Local (Set.Icc a k) Q := by
      exact ((charge_local J Δ h u v ha').mono Set.Ico_subset_Icc_self).add
        (((link_local (by simp; omega) (by simp; omega)).smul _).smul _)
    exact (link_local (S := Set.Icc (b-1) b) (by simp) (by simp)).liouv_zero hQL
      (by apply Set.disjoint_left.mpr; simp only [Set.mem_Icc]; omega)
  have r₀ : liouv (link L J Δ a) R = 0 := by
    have hRL : Local (Set.Ico (k-1) b) R := by
      exact ((charge_local J Δ h u v hb').mono (by intro i; simp [Set.mem_Ico]; omega)).add
        (((link_local (by simp; omega) (by simp; omega)).smul _).smul _)
    exact (link_local (S := Set.Icc (a-1) a) (by simp) (by simp)).liouv_zero hRL
      (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico,Set.mem_Icc]; omega)
  rw [current_eq J Δ h u v (by omega) (by omega),
    ← isolated_current J Δ h u v ha' hb' hl (.inr ha) (.inr hb)]
  change liouv _ Q - liouv _ (Q - dephase U Q) = _ - liouv _ (dephase U R)
  rw [eq, add_liouv, liouv_sub (link L J Δ b), l₀, he,
    show -(R - dephase U R) = dephase U R - R by abel, liouv_sub, r₀]
  unfold Q
  abel

theorem Rotation.padded (hr : Rotation J Δ h a b ρ U)
    (ha : a+1 < k) (hb : k+1 < b) (hl : b ≤ L) (u v : ℝ) :
    Local (pad a b) (current (H L J Δ h) (density L J Δ h u v) k -
      liouv (H L J Δ h) (correction U (leftPart L J Δ h u v a k))) := by
  rw [hr.residue ha hb hl]
  have ht : Set.Ico a b ⊆ pad a b := by intro i; simp [pad]; omega
  have h₁ := hr.loc.dephase (left_local J Δ h u v (a := a) (b := b) (k := k) (by omega) (by omega))
  have h₂ := hr.loc.dephase (right_local J Δ h u v (a := a) (b := b) (k := k) (by omega) (by omega))
  exact ((link_local (by simp [pad]; omega) (by simp [pad]; omega)).comm
    (h₁.mono ht)).sub ((link_local (by simp [pad]; omega) (by simp [pad]; omega)).comm (h₂.mono ht))

theorem exp_half {c : ℝ} (hc : 1 ≤ c) : exp (-c) ≤ 1/2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith [exp_one_gt_d9, exp_le_exp.mpr hc]

theorem exp_mid {c : ℝ} (hc : 0 ≤ c) {d : ℕ} (hd : m ≤ 2*d+4) :
    exp (-c) ^ d ≤ exp (2*c) * exp (-c * m / 2) := by
  rw [← exp_nat_mul, ← exp_add, exp_le_exp]
  have : (m:ℝ) ≤ 2*d+4 := by exact_mod_cast hd
  nlinarith [mul_le_mul_of_nonneg_left this hc]

/-- Physical-unit norm constant for local cut correctors and residuals on a block. -/
def budget (J Δ W c : ℝ) :=
  (2 + 2 * coupling J Δ + 16 * coupling J Δ * exp (2*c)) * width J Δ W

theorem budget_pos (J Δ c : ℝ) (hw : 0 ≤ W) : 0 < budget J Δ W c := by
  have := coupling_nonneg J Δ
  exact mul_pos (by positivity) (width_pos J Δ hw)

theorem Rotation.error {c : ℝ} (hr : Rotation J Δ h a b (exp (-c)) U)
    (hc : 1 ≤ c) (hh : ∀ x, |h x| ≤ W) (ha : a+1 < k) (hb : k+1 < b)
    (hm : b-a = m) (hk : k = a+m/2) (hl : b ≤ L) (hu : u^2+v^2 = 1) :
    ‖current (H L J Δ h) (density L J Δ h u v) k -
      liouv (H L J Δ h) (correction U (leftPart L J Δ h u v a k))‖ ≤
      budget J Δ W c * m * exp (-c*m/2) := by
  rw [hr.residue ha hb hl]
  have h₁ := hr.left_edge (exp_pos _).le (exp_half hc) hh (a := a) (k := k)
    (by omega) (by omega) u v
  have h₂ := hr.right_edge (exp_pos _).le (exp_half hc) hh (a := a) (k := k)
    (by omega) (by omega) u v
  refine (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  rw [hm]
  have hg := coupling_nonneg J Δ
  have hw := (abs_nonneg _).trans (hh k)
  have hD := magnitude_nonneg (u := u) (v := v) J Δ hw
  have hd := magnitude_le J Δ hw hu
  have he := (width_pos J Δ hw).le
  have hm' (d : ℕ) (h : m ≤ 2*d+4) :
      8 * coupling J Δ * (m:ℝ) * magnitude J Δ W u v * exp (-c)^d ≤
      8 * coupling J Δ * m * width J Δ W * (exp (2*c) * exp (-c*m/2)) := by
    gcongr
    exact exp_mid (by linarith) h
  refine (add_le_add (hm' _ (by omega)) (hm' _ (by omega))).trans ?_
  unfold budget
  rw [show ∀ A B C D E : ℝ, 8*A*B*C*(D*E)+8*A*B*C*(D*E) = (16*A*D)*C*B*E
    from by intros; ring]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem budget_bounds (J Δ c : ℝ) (hw : 0 ≤ W) :
    width J Δ W ≤ budget J Δ W c ∧
    2 * width J Δ W ≤ budget J Δ W c ∧
    2 * coupling J Δ * width J Δ W ≤ budget J Δ W c := by
  have hg := coupling_nonneg J Δ
  have he : 0 ≤ 16 * coupling J Δ * exp (2*c) := by positivity
  have hd := (width_pos J Δ hw).le
  unfold budget
  refine ⟨le_mul_of_one_le_left hd (by linarith), ?_, ?_⟩ <;>
    apply mul_le_mul_of_nonneg_right _ hd <;> linarith

/-- Norm and residual bounds for a local corrector placed at the midpoint cut
of the block `[a, a + m)`. -/
structure AtCut (J Δ : ℝ) (h : ℕ → ℝ) (u v c C : ℝ) (a m : ℕ) (good : Prop)
    {L : ℕ} (P : Op L) : Prop where
  loc : Local (pad a (a+m)) P
  size : ‖P‖ ≤ C*m
  residual : Local (pad a (a+m)) (current (H L J Δ h) (density L J Δ h u v) (a+m/2) -
    liouv (H L J Δ h) P)
  ok : good → ‖current (H L J Δ h) (density L J Δ h u v) (a+m/2) -
    liouv (H L J Δ h) P‖ ≤ C*m*exp (-c*m/2)
  bad : ¬good → ‖current (H L J Δ h) (density L J Δ h u v) (a+m/2) -
    liouv (H L J Δ h) P‖ ≤ C

theorem make_cut {c : ℝ} (hc : 1 ≤ c) (hh : ∀ x, |h x| ≤ W) (hu : u^2+v^2 = 1)
    (hm : 4 ≤ m) (hl : a+m ≤ L) {good : Prop}
    (hgood : good → ∃ U : Op L, Rotation J Δ h a (a+m) (exp (-c)) U) :
    ∃ P : Op L, AtCut J Δ h u v c (budget J Δ W c) a m good P := by
  have hw := (abs_nonneg _).trans (hh a)
  obtain ⟨_,hA,hB⟩ := budget_bounds J Δ c hw
  have hd := magnitude_le J Δ hw hu
  by_cases hq : good
  · obtain ⟨U, hr⟩ := hgood hq
    let Q := leftPart L J Δ h u v a (a+m/2)
    have ha : a+1 < a+m/2 := by omega
    have hb : a+m/2+1 < a+m := by omega
    have hs : Local (Set.Ico a (a+m)) Q := left_local J Δ h u v (by omega) (by omega)
    refine ⟨correction U Q, (hs.sub (hr.loc.dephase hs)).mono ?_, ?_,
      hr.padded ha hb hl u v, fun _ => hr.error hc hh ha hb (by omega) rfl hl hu,
      fun hg => (hg hq).elim⟩
    · intro i; simp [pad]; omega
    · have hn : ‖Q‖ ≤ (m:ℝ) * width J Δ W := by
        have hb' : a+m/2 < a+m := by omega
        simpa only [Nat.add_sub_cancel_left] using
          (norm_left (L := L) (u := u) (v := v) J Δ (show a < a+m/2 by omega) hb' hh).trans
            (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _))
      apply (norm_sub_le _ _).trans
      refine (add_le_add hn ((dephase_le hr.orth hr.inv _).trans hn)).trans ?_
      linarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg m)]
  · refine ⟨0,local_zero,?_,?_,fun hg => (hq hg).elim, fun _ => ?_⟩
    · rw [norm_zero]
      exact mul_nonneg (budget_pos J Δ c hw).le (Nat.cast_nonneg _)
    · rw [liouv_zero, sub_zero]
      apply (current_local J Δ h u v (by omega)).mono
      intro i; simp only [strip, pad, Set.mem_ofPred_eq]; omega
    · rw [liouv_zero, sub_zero]
      apply (norm_current J Δ (by omega) hh).trans
      exact (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) (coupling_nonneg J Δ))).trans hB

end XXZ
