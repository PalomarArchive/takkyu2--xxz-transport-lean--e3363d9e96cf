module

public import XXZ.Boundary

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
variable {L : ℕ}

def evolve (X O : Op L) (t : ℝ) := heat X t * O * heat (-X) t

theorem evolve_insert (X Y O : Op L) (t : ℝ) (hc : Commute X O) :
    evolve Y O t = changeG Y X t * O * changeG X Y t := by
  have h : Commute O (heat X t) := (hc.symm.smul_right _).exp_right
  have he : heat (-X) t * heat X t = 1 := by simpa using heat_inverse (-X) t
  unfold evolve changeG
  simp only [mul_assoc]
  rw [← mul_assoc O, h.eq, mul_assoc, ← mul_assoc (heat (-X) t), he, one_mul]

theorem Layered.scale {X Y : ℕ → Op L} {a d : ℝ} (h : Layered X Y a d) (t : ℝ) :
    Layered (fun n => t • X n) (fun n => t • Y n) (|t| * a) (|t| * d) := by
  refine ⟨mul_nonneg (abs_nonneg _) h.base,mul_nonneg (abs_nonneg _) h.cost,?_,?_⟩
  · intro n
    rw [norm_smul, norm_smul, Real.norm_eq_abs, ← mul_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.size n) (abs_nonneg _)
  · intro n
    obtain ⟨V,hx,hy,hv,hc⟩ := h.step n
    refine ⟨t • V,by rw [hx,smul_add],by rw [hy,smul_add],?_,?_⟩
    · rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    · intro j hj
      obtain ⟨h₁,h₂⟩ := hc j hj
      exact ⟨(h₁.smul_left _).smul_right _, (h₂.smul_left _).smul_right _⟩

def evolveCost (a d t : ℝ) := restoration (|t| * a) (|t| * d) 1

theorem Layered.both {X Y : ℕ → Op L} {a d : ℝ} (h : Layered X Y a d) (t : ℝ)
    {n m : ℕ} (hn : n ≤ m) :
    ‖pulse X Y t m‖ ≤ evolveCost a d t ∧
    ‖pulse X Y t m - pulse X Y t n‖ ≤ evolveCost a d t * (1/2)^n := by
  have hs := h.scale t
  simpa only [pulse,changeG,heat,one_smul,smul_neg,evolveCost] using
    And.intro (hs.bound zero_le_one (le_refl 1) m) (hs.close zero_le_one (le_refl 1) hn)

theorem Layered.evolution {X Y : ℕ → Op L} {a d : ℝ} (h : Layered X Y a d)
    {O : Op L} (hc : ∀ i, Commute (X i) O) (t : ℝ) {n m : ℕ} (hn : n ≤ m) :
    ‖evolve (Y m) O t‖ ≤ (evolveCost a d t)^2 * ‖O‖ ∧
    ‖evolve (Y m) O t - evolve (Y n) O t‖ ≤
      2 * (evolveCost a d t)^2 * ‖O‖ * (1/2)^n := by
  obtain ⟨hm,he⟩ := h.both t hn
  obtain ⟨hf,hg⟩ := h.flip.both t hn
  have hk := (h.flip.both t (le_refl n)).1
  have hp := (norm_nonneg _).trans hm
  rw [evolve_insert _ _ _ t (hc m), evolve_insert _ _ _ t (hc n)]
  change ‖pulse Y X t m * O * pulse X Y t m‖ ≤ _ ∧
    ‖pulse Y X t m * O * pulse X Y t m - pulse Y X t n * O * pulse X Y t n‖ ≤ _
  constructor
  · exact ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hf (norm_nonneg O)))
      hm (norm_nonneg _) (by positivity))).trans_eq (by ring)
  · rw [show pulse Y X t m * O * pulse X Y t m - pulse Y X t n * O * pulse X Y t n =
        (pulse Y X t m - pulse Y X t n) * O * pulse X Y t m +
        pulse Y X t n * O * (pulse X Y t m - pulse X Y t n) by noncomm_ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hg (norm_nonneg O)))
        hm (norm_nonneg _) (by positivity)))
      ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg O)))
        he (norm_nonneg _) (by positivity)))).trans_eq ?_)
    ring

variable (J Δ : ℝ) {W : ℝ} {h : ℕ → ℝ} {k : ℕ}

/-- Retains at least three sites on each side of the cut even at truncation radius zero. -/
def core (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (k n : ℕ) :=
  glued L J Δ h 0 k L (n+2)
def outsideCore (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (k n : ℕ) :=
  core L J Δ h k n - core L J Δ h k 0

theorem core_local (h : ℕ → ℝ) (hk : 0 < k) (hl : k < L) (n : ℕ) :
    Local (Set.Ico (k-(n+3)) (k+(n+3))) (core L J Δ h k n) :=
  (shell_support (L := L) J Δ h hk hl (n+2)).2.mono (by
    intro i; simp only [Set.mem_Ico,lo,hi]; omega)

theorem core_step (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hl : k < L) (n : ℕ) :
    ∃ V : Op L, core L J Δ h k n = core L J Δ h k (n+1) + V ∧
      2*‖V‖ ≤ 4*strength J Δ W ∧
      (∀ O, Local (strip k) O → Commute V O) ∧
      ∀ j, j < n → Commute V (core L J Δ h k j) := by
  obtain ⟨h₁,h₂⟩ := central hk hl (n+2)
  obtain ⟨V,he,hv,hV⟩ := grow_both (L := L) (u := lo 0 k (n+3)) (v := hi L k (n+3))
    J Δ hh (by unfold lo; omega) (by unfold lo; omega) (h₁.trans h₂)
      (by unfold hi; omega) (by unfold hi; omega)
  refine ⟨V,he,hv,?_,?_⟩
  · intro O hO
    exact hV.commute hO (by
      apply Set.disjoint_left.mpr
      simp only [shell, strip, lo, hi, Set.mem_ofPred_eq]
      omega)
  · intro j hj
    exact hV.commute (core_local J Δ h hk hl j) (by
      apply Set.disjoint_left.mpr
      simp only [shell, lo, hi, Set.mem_ofPred_eq,Set.mem_Ico]
      omega)

theorem core_comm (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hl : k < L)
    {O : Op L} (hO : Local (strip k) O) (n : ℕ) :
    Commute (outsideCore L J Δ h k n) O := by
  induction n with
  | zero => rw [outsideCore,sub_self]; exact Commute.zero_left _
  | succ n ih =>
    obtain ⟨V,he,_,hc,_⟩ := core_step J Δ hh hk hl n
    rw [show outsideCore L J Δ h k (n+1) = outsideCore L J Δ h k n - V by
      unfold outsideCore; rw [he]; abel]
    exact ih.sub_left (hc _ hO)

theorem core_layers (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hl : k < L) :
    Layered (outsideCore L J Δ h k) (core L J Δ h k)
      (36*strength J Δ W) (4*strength J Δ W) := by
  have hp := strength_nonneg J Δ ((abs_nonneg _).trans (hh 0))
  refine ⟨by positivity,by positivity,?_,?_⟩
  · intro n
    have hb (i : ℕ) : ‖core L J Δ h k i‖ ≤ 4*strength J Δ W*(↑(i+2:ℕ)+1) :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans (shell_size J Δ hh hk hl _)
    unfold outsideCore
    apply (add_le_add_left (norm_sub_le _ _) _).trans
    have h₁ := hb n
    have h₂ := hb 0
    push_cast at h₁ h₂
    nlinarith
  · intro n
    obtain ⟨V,he,hv,_,hc⟩ := core_step J Δ hh hk hl n
    refine ⟨V,by unfold outsideCore; rw [he]; abel, he,hv,?_⟩
    rintro j rfl
    exact ⟨(hc j (by omega)).sub_right (hc 0 (by omega)),hc j (by omega)⟩

def motion (J Δ W t : ℝ) := (evolveCost (36*strength J Δ W) (4*strength J Δ W) t)^2

theorem motion_nonneg (W t : ℝ) : 0 ≤ motion J Δ W t := sq_nonneg _

theorem evolve_local (h : ℕ → ℝ) (hk : 0 < k) (hl : k < L)
    {O : Op L} (hO : Local (strip k) O) (n : ℕ) (t : ℝ) :
    Local (Set.Ico (k-(n+3)) (k+(n+3))) (evolve (core L J Δ h k n) O t) := by
  have hA := core_local J Δ h hk hl n
  exact ((hA.smul t).exponential.mul (hO.mono (by
    intro i; simp only [strip,Set.mem_ofPred_eq,Set.mem_Ico]; omega))).mul
    (hA.neg.smul t).exponential

theorem evolve_bound (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hl : k < L)
    {O : Op L} (hO : Local (strip k) O) (n : ℕ) (t : ℝ) :
    ‖evolve (core L J Δ h k n) O t‖ ≤ motion J Δ W t * ‖O‖ :=
  ((core_layers J Δ hh hk hl).evolution (core_comm J Δ hh hk hl hO) t (le_refl n)).1

theorem evolve_full (hh : ∀ i, |h i| ≤ W) (hk : 0 < k) (hl : k < L)
    {O : Op L} (hO : Local (strip k) O) (n : ℕ) (t : ℝ) :
    ‖evolve (H L J Δ h) O t‖ ≤ motion J Δ W t * ‖O‖ ∧
    ‖evolve (H L J Δ h) O t - evolve (core L J Δ h k n) O t‖ ≤
      2 * motion J Δ W t * ‖O‖ * (1/2)^n := by
  have he : core L J Δ h k (max L n) = H L J Δ h := by
    rw [core,glued,show lo 0 k (max L n+2) = 0 by unfold lo; omega,
      show hi L k (max L n+2) = L by unfold hi; omega,segH_all]
  rw [← he]
  exact (core_layers J Δ hh hk hl).evolution (core_comm J Δ hh hk hl hO) t (le_max_right L n)

end XXZ
