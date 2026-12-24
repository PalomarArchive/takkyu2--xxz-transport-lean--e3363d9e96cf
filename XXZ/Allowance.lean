module

public import XXZ.InverseMass

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real Atom

def quarter (k : ℕ) := 1/(4*wave k)
def middle (k : ℕ) := 9/(2*wave k)
def innerBound (lam : ℝ) (k : ℕ) := exp (3*wave k) * exp (-lam)
def generatorBound (lam : ℝ) (k : ℕ) :=
  (gain lam k)^3 * exp (22*wave k) * exp (-lam)

theorem quarter_pos (k : ℕ) : 0 < quarter k := by
  have := wave_pos k
  unfold quarter
  positivity

theorem middle_pos (k : ℕ) : 0 < middle k := by
  have := wave_pos k
  unfold middle
  positivity

theorem middle_reserve (k : ℕ) : middle k + quarter k + quarter k = reserve k := by
  unfold middle quarter reserve
  have := wave_pos k
  field_simp
  ring

theorem middle_next (k : ℕ) : reserve (k+1) + 1/(2*wave k) = middle k := by
  rw [reserve_next,middle]
  have := wave_pos k
  field_simp
  ring

theorem innerBound_pos (lam : ℝ) (k : ℕ) : 0 < innerBound lam k := by
  unfold innerBound; positivity

theorem generatorBound_pos (lam : ℝ) (k : ℕ) : 0 < generatorBound lam k := by
  have := gain_pos lam k
  unfold generatorBound
  positivity

theorem exp_floor_one : 2718/1000 ≤ exp 1 := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1) 9)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_integer {n : ℕ} : (2718/1000:ℝ)^n ≤ exp n := by
  have he := pow_le_pow_left₀ (by norm_num) exp_floor_one n
  rwa [← exp_nat_mul,mul_one] at he

theorem exp_two_lower : 5 ≤ exp 2 := by
  have h := exp_integer (n := 2)
  norm_num at h
  exact le_trans (by norm_num) h

theorem exp_three_lower : 20 ≤ exp 3 := by
  have h := exp_integer (n := 3)
  norm_num at h
  exact le_trans (by norm_num) h

theorem exp_eleven_lower : 24576 ≤ exp 11 := by
  have h := exp_integer (n := 11)
  norm_num at h
  exact le_trans (by norm_num) h

theorem inner_const (k : ℕ) : 1 + 4*exp (wave k) ≤ exp (3*wave k) := by
  have h := one_le_exp_iff.mpr (wave_pos k).le
  apply le_trans _ (exp_le_exp.mpr (show 2+wave k ≤ 3*wave k by linarith [wave_one k]))
  rw [exp_add]
  nlinarith [exp_two_lower]

theorem quarter_const (k : ℕ) : 4*(1+(quarter k)⁻¹) ≤ 20*wave k := by
  rw [quarter,one_div,inv_inv]
  linarith [wave_one k]

theorem dress_const (k : ℕ) : 1+20*wave k ≤ exp (4*wave k) := by
  apply le_trans _ (exp_le_exp.mpr (show 3+wave k ≤ 4*wave k by linarith [wave_one k]))
  rw [exp_add]
  apply le_trans _ (mul_le_mul exp_three_lower (add_one_le_exp (wave k))
    (by linarith [wave_one k]) (exp_pos _).le)
  linarith

theorem inverse_const (k : ℕ) :
    24576 * (1+20*wave k+(20*wave k)^2) * exp (3*wave k) ≤ exp (22*wave k) := by
  have hw := wave_pos k
  have h₁ : 24576 ≤ exp (11*wave k) :=
    exp_eleven_lower.trans (exp_le_exp.mpr (by linarith [wave_one k]))
  have h₂ : 1+20*wave k+(20*wave k)^2 ≤ (exp (4*wave k))^2 :=
    le_trans (by nlinarith) (pow_le_pow_left₀ (by positivity) (dress_const k) 2)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul h₁ h₂ (by positivity) (exp_pos _).le) (exp_pos _).le)
  rw [sq,← exp_add,← exp_add,← exp_add]
  apply le_of_eq
  congr 1
  ring

theorem inverse_cost (lam : ℝ) (k : ℕ) :
    factor (gain lam k) * (innerBound lam k + 20*wave k*innerBound lam k +
      20*wave k*(20*wave k*innerBound lam k)) ≤ generatorBound lam k := by
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (inverse_const k) (exp_pos (-lam)).le) (by have := gain_pos lam k; positivity : 0 ≤ (gain lam k)^3)
  rw [factor,abs_of_pos (gain_pos _ _),generatorBound,innerBound]
  linarith only [he]

namespace Atom.Small

variable {m k : ℕ} {lam r s A : ℝ} {us ds : List (Atom m)}

theorem attach (h : Small lam s A us) (hd : Small lam s (exp (-lam)) ds)
    (hl : 0 ≤ lam) (hr : 0 ≤ r) (hs : r+quarter k ≤ s) :
    Small lam r (20*wave k*A) (Atom.dressed us ds) := by
  refine (h.dressed hd hr (quarter_pos _) hs).mono ?_
  apply le_trans (mul_le_of_le_one_right (mul_nonneg (by have := quarter_pos k; positivity) h.nonneg)
    (exp_le_one_iff.mpr (by linarith)))
  exact mul_le_mul_of_nonneg_right (quarter_const _) h.nonneg

theorem generator (hl : 0 ≤ lam) (h : Small lam (reserve k) (innerBound lam k) us)
    (hd : Small lam (reserve k) (exp (-lam)) ds) :
    Small lam (middle k) (generatorBound lam k)
      (us.flatMap (inverseTerms (gain lam k) ds)) := by
  have h₁ := h.attach hd hl (add_nonneg (middle_pos k).le (quarter_pos k).le)
    (middle_reserve k).le
  have h₂ : middle k + quarter k ≤ reserve k :=
    le_trans (le_add_of_nonneg_right (quarter_pos _).le) (middle_reserve _).le
  have h₃ := h₁.attach (hd.lower h₂) hl (middle_pos k).le (le_refl _)
  have he : middle k ≤ middle k + quarter k := le_add_of_nonneg_right (quarter_pos _).le
  exact ((h.lower (he.trans h₂)).inverse (h₁.lower he) h₃ _).mono (inverse_cost lam k)

end Atom.Small

namespace Stage

variable {m k : ℕ} {lam : ℝ} (S : Stage m lam k)

theorem candidate_mass : Small lam (reserve k) (exp (wave k)*exp (-lam)) S.candidates :=
  S.stock.right.small.expanded

theorem fast_mass : Small lam (reserve k) (4*(exp (wave k)*exp (-lam))) S.fast :=
  (S.candidate_mass.bright k S.ds).reflect abs_one

theorem light_mass : Small lam (reserve k) (innerBound lam k)
    (S.candidates.map (bright lam k S.ds)) := by
  apply (S.candidate_mass.bright k S.ds).mono
  rw [innerBound,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [inner_const k]) (exp_pos _).le

theorem generator_mass : Small lam (middle k) (generatorBound lam k) S.generator := by
  have h := S.light_mass.generator S.positive S.stock.left.small
  rw [List.flatMap_map] at h
  exact h.reflect (by norm_num : |(-1:ℝ)| = 1)

theorem inner_mass (n : ℕ) : Small lam (reserve k) (innerBound lam k) (S.inner n) := by
  have hn : |-(n+1:ℝ)⁻¹| ≤ 1 := by
    rw [abs_neg,abs_inv,abs_of_pos (by positivity : 0 < (n+1:ℝ))]
    exact inv_le_one_of_one_le₀ (by simp)
  refine (S.stock.right.small.append (S.fast_mass.scale _)).mono ?_
  have he := mul_le_of_le_one_left S.fast_mass.nonneg hn
  unfold innerBound
  linarith only [he,mul_le_mul_of_nonneg_right (inner_const k) (exp_pos (-lam)).le]

end Stage

end XXZ
