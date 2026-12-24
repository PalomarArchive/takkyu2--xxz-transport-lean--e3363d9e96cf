module

public import XXZ.LengthChoice

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


theorem exp_seven : 2 ≤ exp (7/10) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 7/10) 5)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem exp_quarters : 40/19 ≤ exp (3/4) := by
  apply le_trans _ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3/4) 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem powers_two (n : ℕ) : (2:ℝ)^n ≤ exp (7/10*n) := by
  rw [mul_comm,exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_seven _

theorem powers_high (n : ℕ) : exp (-3/4*n) ≤ (19/40:ℝ)^n := by
  rw [show -3/4*(n:ℝ) = -((n:ℝ)*(3/4)) by ring,exp_neg,exp_nat_mul,← inv_pow]
  apply pow_le_pow_left₀ (by positivity)
  exact (inv_le_inv₀ (exp_pos _) (by norm_num : (0:ℝ)<40/19)).mpr exp_quarters
    |>.trans_eq (by norm_num)

theorem eventually_expense (A : ℝ) : ∀ᶠ k : ℕ in atTop, A * (k:ℝ)^2 ≤ exp (k/100) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (A*300^3)
  filter_upwards [eventually_ge_atTop K] with k hk
  have h₁ : A*300^3 ≤ (k:ℝ) := hK.le.trans (by exact_mod_cast hk)
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)/300)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp ((k:ℝ)/300))) 3
  rw [← exp_nat_mul,show (↑(3:ℕ):ℝ) * ((k:ℝ)/300) = (k:ℝ)/100 by push_cast; ring] at h₂
  apply le_trans _ h₂
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (k:ℝ))]

theorem eventually_constant (A : ℝ) : ∀ᶠ k : ℕ in atTop, A ≤ exp (k/100) := by
  obtain ⟨K,hK⟩ := exists_nat_gt (A*100)
  filter_upwards [eventually_ge_atTop K] with k hk
  have h₁ : A*100 ≤ (k:ℝ) := hK.le.trans (by exact_mod_cast hk)
  linarith only [h₁,add_one_le_exp ((k:ℝ)/100)]

def scaleRoot (J Δ W : ℝ) (k : ℕ) := exp (-(3/4)*disorderLog J Δ W*k)
def massScale (k : ℕ) := exp (-15*(k:ℝ))
def signalScale (x : ℝ) (k : ℕ) := x * exp (-(3/4)*(k:ℝ))
def freqScale (w : ℝ) (k : ℕ) := w * exp (-16*(k:ℝ))

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


theorem error_exact (J Δ W : ℝ) :
    G.depthError J Δ W = exp (-(7/4)*disorderLog J Δ W*G.k) := by
  have h : (G.radius:ℝ)+1 = 4*(G.k:ℝ) := by
    exact_mod_cast (show G.radius+1=4*G.k by have := G.depth; unfold radius; omega)
  rw [depthError,escape,h,decay,disorderLog]
  congr 1
  ring

theorem tails_fit (hs : Scales J Δ W) :
    hopping J W^(2*G.k) ≤ G.depthError J Δ W := by
  apply (pow_le_pow_left₀ hs.hop_pos.le hs.hop_le _).trans
  rw [← exp_nat_mul,G.error_exact,exp_le_exp]
  push_cast
  linarith only [mul_nonneg (by linarith only [hs.log_lower] : 0 ≤ disorderLog J Δ W)
    (Nat.cast_nonneg (α := ℝ) G.k)]

theorem count (hd : G.d ≤ G.k) :
    (G.m:ℝ) ≤ 21*G.k+11 := by exact_mod_cast G.size_max hd

theorem length_count : (G.len:ℝ) = 10*G.k+4 := by unfold len; push_cast; rfl

theorem size_simple (hd : G.d ≤ G.k) : (G.m:ℝ) ≤ 32*G.k := by
  have hk : (1:ℝ) ≤ G.k := by exact_mod_cast G.depth
  linarith only [G.count hd,hk]

theorem mass_fit {β : ℝ} (hs : Scales J Δ W) (hβ : 0 ≤ β) (hd : G.d ≤ G.k)
    (hK : exp 8 / coldFactor J Δ W β ≤ exp (G.k/100)) :
    massScale G.k ≤ G.baseMass J Δ W β := by
  have h₀ := coldFactor_pos J Δ hs.positive.le hβ
  have h₁ : (2:ℝ)^G.m ≤ exp ((147/10)*G.k + 8) :=
    (powers_two G.m).trans (exp_le_exp.mpr (by linarith only [G.count hd]))
  rw [baseMass,le_div_iff₀ (by positivity : (0:ℝ) < 2^G.m),massScale]
  have h₂ := (div_le_iff₀ h₀).mp hK
  apply (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans
  rw [← exp_add]
  apply le_of_mul_le_mul_left _ (exp_pos ((G.k:ℝ)/100))
  rw [← exp_add]
  apply le_trans _ h₂
  rw [exp_le_exp]
  linarith only [Nat.cast_nonneg (α := ℝ) G.k]

end Layout

end Band

end XXZ
