module

public import XXZ.Restore

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

/-- Abstract family of symmetric interval half-Gibbs matrices equipped with
bounded relative bond-restoration factors and exponentially accurate
finite-radius approximations. -/
structure Chain {L : ℕ} (S : ℕ → ℕ → Op L) (M : ℝ) : Prop where
  large : 1 ≤ M
  support : ∀ a b, a < b → b ≤ L → Local (Set.Ico a b) (S a b)
  symm : ∀ a b, a < b → b ≤ L → (S a b)ᵀ = S a b
  ne : ∀ a b, a < b → b ≤ L → S a b ≠ 0
  edge : ∀ a k b, a < k → k < b → b ≤ L → ∀ n : ℕ,
    ∃ A V : Op L, S a b = S a k * S k b * A ∧ Stable M A ∧ Stable M V ∧
      Local (Set.Ico (k-(n+1)) (k+(n+1))) V ∧ ‖A-V‖ ≤ M * (1/2)^n

def ratio (M : ℝ) := 1 - fraction M/2
def amplitude (M : ℝ) := 1 + 12 * M^4 / fraction M
def reach (n : ℕ) := n*(n+1)
def attenuation (M : ℝ) (n : ℕ) := min 1 (amplitude M * ratio M ^ n)

variable {L i j k a b n : ℕ} {M : ℝ} {S : ℕ → ℕ → Op L} {Y A : Op L}

theorem ratio_range (hm : 1 ≤ M) : 1/2 ≤ ratio M ∧ ratio M < 1 := by
  unfold ratio
  constructor <;> linarith [fraction_le hm, fraction_pos (show 0 < M by linarith)]

theorem amplitude_one (hm : 1 ≤ M) : 1 ≤ amplitude M := by
  have := fraction_pos (show 0 < M by linarith)
  exact le_add_of_nonneg_right (by positivity)

theorem attenuation_nonneg (hm : 1 ≤ M) (n : ℕ) : 0 ≤ attenuation M n := by
  have h₁ := (ratio_range hm).1
  have h₂ := amplitude_one hm
  have h₃ : 0 < ratio M := by linarith
  have h₄ : 0 < amplitude M := by linarith
  exact le_min (by norm_num) (by positivity)

theorem attenuate (hm : 1 ≤ M) (n : ℕ) :
    (1 - fraction M)*attenuation M n + 6*M^3*(M*(1/2)^n) ≤
      amplitude M * ratio M ^ (n+1) := by
  have h₁ := (ratio_range hm).1
  have h₂ := fraction_le hm
  have h₃ := fraction_pos (show 0 < M by linarith)
  have h₄ : 0 < ratio M := by linarith
  have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h₁ n
  have e : amplitude M * (fraction M / 2) = fraction M/2 + 6*M^4 := by
    unfold amplitude
    field_simp
    ring
  have e' : 6 * M^4 ≤ amplitude M * (fraction M / 2) := by linarith
  calc
    _ = (1 - fraction M)*attenuation M n + (6*M^4)*(1/2)^n := by ring
    _ ≤ (1 - fraction M)*(amplitude M * ratio M ^ n) +
        (amplitude M * (fraction M/2)) * ratio M ^ n := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
      · exact mul_le_mul e' hp (by positivity) (by have := amplitude_one hm; positivity)
    _ = _ := by rw [pow_succ]; unfold ratio; ring

theorem Blend.mono {s : Bool} {P : Op L} {τ ε ε' : ℝ} (h : Blend i P Y s τ ε)
    (he : ε ≤ ε') : Blend i P Y s τ ε' := by
  intro C D hc hd
  exact (h C D hc hd).trans (mul_le_mul_of_nonneg_right he (avg_nonneg C D (gram_psd P)))

theorem Chain.blend (hs : Chain S M) (s : Bool) (hY : Local (Set.Ici j) Y) (hy : ‖Y‖ ≤ 1)
    (hai : a ≤ i) (hij : i + reach n ≤ j) (hjb : j ≤ b) (hab : a < b) (hb : b ≤ L) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧ Blend i (S a b) Y s τ (attenuation M n) := by
  induction n generalizing a i s with
  | zero =>
    have he : attenuation M 0 = 1 := by
      simp [attenuation, min_eq_left (amplitude_one hs.large)]
    rw [he]
    exact ⟨0,by simp,Blend.base i j (by omega) _ s hY hy⟩
  | succ n ih =>
    by_cases hcap : 1 ≤ amplitude M * ratio M ^ (n+1)
    · rw [attenuation, min_eq_left hcap]
      exact ⟨0,by simp,Blend.base i j (by omega) _ s hY hy⟩
    let k := i+1
    let r := k+(n+1)
    have e : reach (n+1) = reach n + 2*(n+1) := by unfold reach; ring
    have ha : a < k := by omega
    have hk : k < b := by omega
    have hr : r + reach n ≤ j := by omega
    obtain ⟨τ,ht,hh⟩ := ih (!s) (show k ≤ r by omega) hr hk
    obtain ⟨A,V,hS,hA,hV,hv,he⟩ := hs.edge a k b ha hk hb n
    have hP := (hs.support a k ha (hk.le.trans hb)).mono Set.Ico_subset_Iio_self
    have hQ := (hs.support k b hk hb).mono Set.Ico_subset_Ici_self
    have hτ := mix_abs (fraction_pos (show 0 < M by linarith [hs.large])).le
      (fraction_le hs.large) ht (expected_le _ (hs.ne k b hk hb) hy)
    refine ⟨_,hτ,?_⟩
    rw [hS,attenuation,min_eq_right (le_of_not_ge hcap)]
    exact (hh.restore ht (attenuation_nonneg hs.large n) (min_le_left _ _) (show i ≤ k by omega)
      (by omega) (by omega) hP hQ (hs.symm _ _ hk hb) (hs.ne _ _ hk hb)
      hY hy hs.large hA hV (hv.mono Set.Ico_subset_Iio_self) he).mono (attenuate hs.large n)

def connected (s : Bool) (P X Y : Op L) :=
  trace (X * mark s P Y) / trace (gram P) - expected P X * expected P Y

theorem mark_smul (s : Bool) (P Y : Op L) (c : ℝ) :
    mark s P (c • Y) = c • mark s P Y := by
  unfold mark
  split <;> simp

theorem expected_smul (P X : Op L) (c : ℝ) :
    expected P (c • X) = c * expected P X := by
  simp only [expected, smul_mul_assoc, trace_smul, smul_eq_mul, mul_div_assoc]

theorem connected_smul (s : Bool) (P X Y : Op L) (c d : ℝ) :
    connected s P (c • X) (d • Y) = c*d * connected s P X Y := by
  simp only [connected, expected_smul, mark_smul, smul_mul_assoc, mul_smul_comm,
    trace_smul, smul_eq_mul]
  ring

theorem connected_flip {P : Op L} (he : Pᵀ = P) (X Y : Op L) :
    connected true P X Y = connected true P Y X := by
  have e : trace (X * mark true P Y) = trace (Y * mark true P X) := by
    change trace (X * (P*Y*Pᵀ)) = trace (Y * (P*X*Pᵀ))
    rw [he, ← mul_assoc, ← mul_assoc X, mul_assoc (X*P), trace_mul_comm (X*P)]
    simp only [mul_assoc]
  rw [connected, connected, e, mul_comm (expected P X)]

theorem Chain.small (hs : Chain S M) (s : Bool) (hA : Local (Set.Iio i) A) (ha : ‖A‖ ≤ 1)
    (hY : Local (Set.Ici j) Y) (hy : ‖Y‖ ≤ 1)
    (hai : a ≤ i) (hij : i + reach n ≤ j) (hjb : j ≤ b) (hab : a < b) (hb : b ≤ L) :
    |connected s (S a b) A Y| ≤ 2 * attenuation M n := by
  obtain ⟨τ,_,hh⟩ := hs.blend s hY hy hai hij hjb hab hb
  have hn := hs.ne a b hab hb
  have ht := hh.test (hs.symm _ _ hab hb) hn
  have hp := gram_trace_pos hn
  have hZ : massAvg 1 A (gram (S a b)) ≤ trace (gram (S a b)) := by
    have e := hs_mul_left (S a b) ha
    have hz : trace ((S a b)ᵀ * S a b) = trace (gram (S a b)) := trace_mul_comm _ _
    rw [massAvg, pair_gram, pair_gram, one_mul]
    rw [one_pow, one_mul] at e
    linarith
  have h₁ := (hh 1 A local_one hA).trans
    (mul_le_mul_of_nonneg_left hZ (attenuation_nonneg hs.large n))
  simp only [pair,transpose_one,one_mul] at h₁
  have h₂ : |trace (A * mark s (S a b) Y) / trace (gram (S a b)) -
      τ * expected (S a b) A| ≤ attenuation M n := by
    rw [expected, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    exact h₁
  have h₃ : |(τ - expected (S a b) Y)*expected (S a b) A| ≤ attenuation M n := by
    rw [abs_mul, abs_sub_comm τ]
    exact (mul_le_mul ht (expected_le _ hn ha) (abs_nonneg _)
      (attenuation_nonneg hs.large n)).trans_eq (mul_one _)
  unfold connected
  rw [show ∀ x y z : ℝ, x - y*z = x-τ*y + (τ-z)*y by intros; ring]
  exact (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq (two_mul _).symm)

theorem Chain.decay (hs : Chain S M) (s : Bool) (hA : Local (Set.Iio i) A)
    (hY : Local (Set.Ici j) Y)
    (hai : a ≤ i) (hij : i + reach n ≤ j) (hjb : j ≤ b) (hab : a < b) (hb : b ≤ L) :
    |connected s (S a b) A Y| ≤ 2 * amplitude M * ratio M ^ n * ‖A‖ * ‖Y‖ := by
  by_cases ea : A = 0
  · simp [ea,connected,expected]
  by_cases ey : Y = 0
  · cases s <;> simp [ey,connected,expected,mark]
  have h₁ := norm_pos_iff.mpr ea
  have h₂ := norm_pos_iff.mpr ey
  have he := hs.small s (hA.smul ‖A‖⁻¹) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h₁.ne'])
    (hY.smul ‖Y‖⁻¹) (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ h₂.ne'])
    hai hij hjb hab hb
  rw [connected_smul, abs_mul, abs_of_pos (by positivity : 0 < ‖A‖⁻¹*‖Y‖⁻¹),
    ← mul_inv, ← div_eq_inv_mul, div_le_iff₀ (mul_pos h₁ h₂)] at he
  refine he.trans ?_
  rw [mul_assoc 2 (amplitude M), mul_assoc (2 * _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _)
    (by norm_num)) (mul_nonneg h₁.le h₂.le)

end XXZ
