module

public import XXZ.Layers
public import XXZ.Mixing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

variable {L k a b n : ℕ} (J Δ : ℝ) {W : ℝ} {h : ℕ → ℝ}

def shell (u a b v : ℕ) := {x : ℕ | (u < a ∧ x ≤ a) ∨ (b < v ∧ b ≤ x+1)}

theorem grow_left {u v : ℕ} (hh : ∀ i, |h i| ≤ W)
    (hu : u ≤ a) (ha : a ≤ u+1) (hab : a < b) :
    ∃ V : Op L, segH L J Δ h a b = segH L J Δ h u b + V ∧
    ‖V‖ ≤ strength J Δ W ∧ Local (shell u a b v) V := by
  rcases hu.eq_or_lt with he|he
  · subst a
    exact ⟨0,(add_zero _).symm, by rw [norm_zero]; exact strength_nonneg J Δ ((abs_nonneg _).trans (hh u)), local_zero⟩
  have e : a = u+1 := by omega
  refine ⟨-(h u • spin L u + link L J Δ a), ?_, ?_, ?_⟩
  · rw [segH_split J Δ h he.le hab.le, show segH L J Δ h u a = _ from
      e.symm ▸ segH_single (L := L) J Δ h u]
    abel
  · rw [norm_neg, strength, div_eq_mul_one_div W]
    exact sum_le_pair (smul_le (hh _) (norm_spin _ _)) (norm_link _ _ _ _)
  · exact (((spin_local (by simp [shell]; omega)).smul _).add
      (link_local (by simp [shell]; omega) (by simp [shell]; omega))).neg

theorem grow_right {u v : ℕ} (hh : ∀ i, |h i| ≤ W)
    (hb : b ≤ v) (hv : v ≤ b+1) (hab : u < b) :
    ∃ V : Op L, segH L J Δ h u b = segH L J Δ h u v + V ∧
    ‖V‖ ≤ strength J Δ W ∧ Local (shell u a b v) V := by
  rcases hb.eq_or_lt with he|he
  · subst v
    exact ⟨0,(add_zero _).symm, by rw [norm_zero]; exact strength_nonneg J Δ ((abs_nonneg _).trans (hh b)), local_zero⟩
  have e : v = b+1 := by omega
  refine ⟨-cell L J Δ h b, ?_, ?_, ?_⟩
  · rw [e, segH_last J Δ h hab.le, add_neg_cancel_right]; rfl
  · rw [norm_neg]; exact norm_cell J Δ L b (hh b)
  · exact (cell_local J Δ h (by simp [shell]; omega) (by simp [shell]; omega)).neg

theorem grow_both {u v : ℕ} (hh : ∀ i, |h i| ≤ W)
    (hu : u ≤ a) (ha : a ≤ u+1) (hab : a < b) (hb : b ≤ v) (hv : v ≤ b+1) :
    ∃ V : Op L, segH L J Δ h a b = segH L J Δ h u v + V ∧
      2*‖V‖ ≤ 4*strength J Δ W ∧ Local (shell u a b v) V := by
  obtain ⟨A,hA,ha',has⟩ := grow_left (L := L) (v := v) J Δ hh hu ha hab
  obtain ⟨B,hB,hb',hbs⟩ := grow_right (L := L) (a := a) J Δ hh hb hv (hu.trans_lt hab)
  exact ⟨B+A,by rw [hA,hB,add_assoc],by linarith [sum_le_pair hb' ha'],hbs.add has⟩

def lo (a k n : ℕ) := max a (k-(n+1))
def hi (b k n : ℕ) := min b (k+(n+1))
def glued (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (a k b n : ℕ) :=
  segH L J Δ h (lo a k n) (hi b k n)
def splitH (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (a k b n : ℕ) :=
  glued L J Δ h a k b n - link L J Δ k

theorem central (ha : a < k) (hb : k < b) (n : ℕ) : lo a k n < k ∧ k < hi b k n := by
  unfold lo hi
  omega

theorem splitH_eq (h : ℕ → ℝ) (ha : a < k) (hb : k < b) :
    splitH L J Δ h a k b n =
      segH L J Δ h (lo a k n) k + segH L J Δ h k (hi b k n) := by
  obtain ⟨hl,hr⟩ := central ha hb n
  rw [splitH, glued, segH_split J Δ h hl.le hr.le]
  abel

theorem shell_support (h : ℕ → ℝ) (ha : a < k) (hb : k < b) (n : ℕ) :
    Local (Set.Ico (lo a k n) (hi b k n)) (splitH L J Δ h a k b n) ∧
    Local (Set.Ico (lo a k n) (hi b k n)) (glued L J Δ h a k b n) := by
  obtain ⟨hl,hr⟩ := central ha hb n
  have h₁ := segH_local (L := L) J Δ h (hl.trans hr)
  exact ⟨h₁.sub (link_local (by simp; omega) (by simp; omega)), h₁⟩

theorem shell_disjoint (a k b j : ℕ) :
    Disjoint (shell (lo a k (j+2)) (lo a k (j+1)) (hi b k (j+1)) (hi b k (j+2)))
      (Set.Ico (lo a k j) (hi b k j)) := by
  apply Set.disjoint_left.mpr
  simp only [shell, lo, hi, Set.mem_ofPred_eq, Set.mem_Ico]
  omega

theorem shell_size (hh : ∀ i, |h i| ≤ W) (ha : a < k) (hb : k < b) (n : ℕ) :
    ‖splitH L J Δ h a k b n‖ + ‖glued L J Δ h a k b n‖ ≤ 4*strength J Δ W*(n+1:ℝ) := by
  obtain ⟨hl,hr⟩ := central ha hb n
  have hs := strength_nonneg J Δ ((abs_nonneg _).trans (hh a))
  have e : (((k - lo a k n : ℕ):ℝ) + ((hi b k n-k : ℕ):ℝ) +
      ((hi b k n - lo a k n : ℕ):ℝ)) ≤ 4*(n+1:ℝ) := by
    exact_mod_cast (show k-lo a k n + (hi b k n-k) + (hi b k n-lo a k n) ≤ 4*(n+1) by
      unfold hi lo; omega)
  rw [splitH_eq J Δ h ha hb, glued]
  apply (add_le_add (sum_le_pair (norm_segH J Δ hl hh) (norm_segH J Δ hr hh))
    (norm_segH J Δ (hl.trans hr) hh)).trans
  linarith [mul_le_mul_of_nonneg_right e hs]

theorem shell_layers (hh : ∀ i, |h i| ≤ W) (ha : a < k) (hb : k < b) :
    Layered (splitH L J Δ h a k b) (glued L J Δ h a k b)
      (4*strength J Δ W) (4*strength J Δ W) := by
  have hs := strength_nonneg J Δ ((abs_nonneg _).trans (hh a))
  refine ⟨by positivity, by positivity, shell_size J Δ hh ha hb, ?_⟩
  intro n
  obtain ⟨hl,hr⟩ := central ha hb n
  obtain ⟨V,he,hv,hV⟩ := grow_both (L := L) (u := lo a k (n+1)) (v := hi b k (n+1))
    J Δ hh (by unfold lo; omega) (by unfold lo; omega) (hl.trans hr)
      (by unfold hi; omega) (by unfold hi; omega)
  refine ⟨V,?_,he,hv,?_⟩
  · unfold splitH glued
    rw [he]
    abel
  · rintro j rfl
    obtain ⟨h₁,h₂⟩ := shell_support (L := L) J Δ h ha hb j
    exact ⟨hV.commute h₁ (shell_disjoint _ _ _ _), hV.commute h₂ (shell_disjoint _ _ _ _)⟩

theorem segH_tpose (h : ℕ → ℝ) (a b : ℕ) :
    (segH L J Δ h a b)ᵀ = segH L J Δ h a b := by
  simp [segH, cell, transpose_sum, spin_transpose, link_transpose]

/-- Unnormalized half-Gibbs matrix `exp (-(β / 2) • segH ...)` on the interval `[a, b)`. -/
def halfGibbs (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β : ℝ) (a b : ℕ) :=
  heat (-segH L J Δ h a b) (β/2)

def maxFactor (J Δ W B : ℝ) :=
  restoration (4*strength J Δ W) (4*strength J Δ W) (B/2)

theorem maxFactor_one {B : ℝ} (hw : 0 ≤ W) (hB : 0 ≤ B) : 1 ≤ maxFactor J Δ W B := by
  have := strength_nonneg J Δ hw
  exact restoration_one (by positivity) (by positivity) (by positivity)

theorem half_local (h : ℕ → ℝ) (β : ℝ) (hab : a < b) :
    Local (Set.Ico a b) (halfGibbs L J Δ h β a b) :=
  ((segH_local J Δ h hab).neg.smul _).exponential

theorem half_tpose (h : ℕ → ℝ) (β : ℝ) :
    (halfGibbs L J Δ h β a b)ᵀ = halfGibbs L J Δ h β a b := by
  rw [halfGibbs,heat, ← Matrix.exp_transpose, transpose_smul, transpose_neg, segH_tpose]

theorem pulse_local (h : ℕ → ℝ) (ha : a < k) (hb : k < b) (t : ℝ) (n : ℕ) :
    Local (Set.Ico (k-(n+1)) (k+(n+1)))
      (pulse (splitH L J Δ h a k b) (glued L J Δ h a k b) t n) := by
  obtain ⟨h₁,h₂⟩ := shell_support (L := L) J Δ h ha hb n
  apply ((h₁.smul t).exponential.mul (h₂.neg.smul t).exponential).mono
  intro i
  simp [lo,hi]
  omega

theorem pulse_full (h : ℕ → ℝ) (ha : a < k) (hb : k < b) (hl : b ≤ L) (β : ℝ)
    (hn : L ≤ n) :
    halfGibbs L J Δ h β a b = halfGibbs L J Δ h β a k * halfGibbs L J Δ h β k b *
      pulse (splitH L J Δ h a k b) (glued L J Δ h a k b) (β/2) n := by
  have h₁ : lo a k n = a := by unfold lo; omega
  have h₂ : hi b k n = b := by unfold hi; omega
  have he : Commute (segH L J Δ h a k) (segH L J Δ h k b) :=
    (segH_local J Δ h ha).commute (segH_local J Δ h hb)
      (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico]; omega)
  unfold halfGibbs pulse changeG
  rw [splitH_eq J Δ h ha hb, glued, h₁, h₂, ← heat_add _ _ _ he.neg_left.neg_right,
    ← neg_add, ← mul_assoc]
  have e (A : Op L) (s : ℝ) : heat (-A) s * heat A s = 1 := by simpa using heat_inverse (-A) s
  rw [e,one_mul]

theorem thermal_chain {β B : ℝ} (hh : ∀ i, |h i| ≤ W) (hβ : β ∈ Set.Icc (0:ℝ) B) :
    Chain (halfGibbs L J Δ h β) (maxFactor J Δ W B) := by
  have hw := (abs_nonneg _).trans (hh 0)
  have ht : 0 ≤ β/2 := by linarith [hβ.1]
  have ht' : β/2 ≤ B/2 := by linarith [hβ.2]
  refine ⟨maxFactor_one J Δ hw (hβ.1.trans hβ.2),
    fun _ _ hab _ => half_local J Δ h β hab,
    fun _ _ _ _ => half_tpose J Δ h β,
    fun _ _ _ _ => heat_ne _ _, ?_⟩
  intro a k b ha hb hl n
  let r := max L n
  have hL : L ≤ r := le_max_left _ _
  have hn : n ≤ r := le_max_right _ _
  have hs := shell_layers (L := L) J Δ hh ha hb
  exact ⟨_,_,pulse_full J Δ h ha hb hl β hL,hs.stable ht ht' r,hs.stable ht ht' n,
    pulse_local J Δ h ha hb _ _, hs.close ht ht' hn⟩

end XXZ
