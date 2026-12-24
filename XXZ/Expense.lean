module

public import XXZ.TrialCost
public import XXZ.Scale

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real

/-- Prefactor `(24 + 20 / a) * D * C²` in the finite-volume Lorentz bound,
using `1 / a` to absorb one power of the block length `m`. -/
def price (D C a : ℝ) := (24 + 20/a) * D * C^2

section
variable {n m a b p D C x w z : ℝ}

theorem inverse_success (hp : exp (-a*m) ≤ p) : 1 / p ≤ exp (a*m) := by
  rw [neg_mul,exp_neg] at hp
  have hp₀ := (inv_pos.mpr (exp_pos _)).trans_le hp
  rw [div_le_iff₀ hp₀]
  rwa [inv_le_iff_one_le_mul₀ (exp_pos _), mul_comm] at hp

theorem loading_price (hn : 0 ≤ n) (hm : 0 ≤ m) (ha : 0 < a) (hp : exp (-a*m) ≤ p)
    (hs : x ≤ 10*n/p) (hw : w ≤ 6*n/p^2) (hd : 0 ≤ D) (C : ℝ) :
    2 * (D * (m^2 * ((C*m)^2 * x))) + 2 * (D * (C^2 * (2 * m^3 * w))) ≤
    price D C a * (m^2 * exp (2*a*m)) * (n*m) := by
  have hie := inverse_success hp
  have hp₀ := (exp_pos _).trans_le hp
  have hx : x ≤ 10*n * exp (a*m) := by
    apply hs.trans
    rw [div_eq_mul_one_div]
    gcongr
  have hpow : exp (2*a*m) = exp (a*m) * exp (a*m) := by
    rw [← exp_add]; congr 1; ring
  have hw' : w ≤ 6*n * exp (2*a*m) := by
    apply hw.trans
    rw [div_eq_mul_one_div, ← one_pow 2 (M := ℝ), ← div_pow, hpow, ← sq]
    gcongr
  have hs' : m ≤ 1/a * exp (a*m) := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ ha]
    linarith [add_one_le_exp (a*m)]
  calc
    _ ≤ 2 * (D * (m^2 * ((C*m)^2 * (10*n * exp (a*m))))) +
        2 * (D * (C^2 * (2 * m^3 * (6*n*exp (2*a*m))))) := by gcongr
    _ = (20 * D * C^2 * n * m^3 * exp (a*m)) * m +
        24 * D * C^2 * n * m^3 * exp (2*a*m) := by ring
    _ ≤ (20 * D * C^2 * n * m^3 * exp (a*m)) * (1/a * exp (a*m)) +
        24 * D * C^2 * n * m^3 * exp (2*a*m) := by gcongr
    _ = _ := by rw [price, hpow]; ring

theorem leakage_price (hn : 0 ≤ n) (hm : 1 ≤ m) (ha : 0 < a) (hp : exp (-a*m) ≤ p)
    (hs : x ≤ 10*n/p) (hz : z ≤ exp (-b*m)*n) (hd : 0 ≤ D) (C : ℝ) :
    D * (m^2 * ((C*m*exp (-b*m/2))^2 * x + C^2*z)) ≤
      price D C a * (m^3 * exp (-(b-a)*m)) * (n*m) := by
  have hie := inverse_success hp
  have hx : x ≤ 10*n * exp (a*m) := by
    apply hs.trans
    rw [div_eq_mul_one_div]
    gcongr
  have hm' : 0 < m := by linarith
  have he : 1 ≤ exp (a*m) := one_le_exp_iff.mpr (by positivity)
  have hz' : z ≤ exp (-b*m)*n * (m^2 * exp (a*m)) :=
    hz.trans (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hm) he))
  calc
    _ ≤ D * (m^2 * ((C*m*exp (-b*m/2))^2 * (10*n*exp (a*m)) +
        C^2*(exp (-b*m)*n * (m^2*exp (a*m))))) := by gcongr
    _ = 11 * D * C^2 * (m^3 * exp (-(b-a)*m)) * (n*m) := by
      have h1 : exp (-b*m/2)^2 = exp (-b*m) := by
        rw [sq, ← exp_add, add_halves]
      have h2 : exp (-(b-a)*m) = exp (-b*m)*exp (a*m) := by
        rw [← exp_add]; congr 1; ring
      rw [mul_pow, h1, h2]
      ring
    _ ≤ _ := by
      unfold price
      have hpos : 0 < 20/a := by positivity
      gcongr
      linarith

end

variable {N m R : ℕ} {β J Δ W u v a b D p y : ℝ} {h : ℕ → ℝ} {G : ℕ → Prop}

/-- Finite-volume Lorentz upper bound in a chain tiled by `N` blocks of length `m`,
combining waiting-time polarization and residual leakage variance bounds. -/
theorem finite_expense (hn : 0 < N) (hm : 4 ≤ m) (ha : 0 < a) (hb : 1 ≤ b)
    (hp : exp (-a*m) ≤ p) (hd : 0 ≤ D) (hu : u^2+v^2 = 1) (hh : ∀ i, |h i| ≤ W)
    (hD : VarControl (energies (N*m) J Δ h) β (basis (N*m) J Δ h) D)
    (hg : ∀ i ∈ range N, G i → ∃ U : Op (N*m), Rotation J Δ h (i*m) (i*m+m) (exp (-b)) U)
    (hw : (∑ i ∈ range (N+1), waitLen G R i ^ 2) ≤ 6*N/p^2)
    (hs : (∑ i ∈ range N, cutLoad G R i ^ 2) ≤ 10*N/p)
    (hz : (∑ i ∈ range N, miss G (R+1) i) ≤ exp (-b*m)*N)
    (hy : 0 < y) :
    F (spectrum J Δ h β u v (N*m)) y ≤ price D (budget J Δ W b) a * expense a b m y := by
  obtain ⟨B,hB⟩ := cuts hb hh hu hm hg
  have ht : TrialSites J Δ h u v b (budget J Δ W b) N m G B := hB
  have hC := (budget_bounds J Δ b ((abs_nonneg _).trans (hh 0))).1
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : 0 < m := by omega
  have hP := (ht.trial_le hD hd hh hu hC hm R).trans
    (loading_price (Nat.cast_nonneg _) (Nat.cast_nonneg _) ha hp hs hw hd _)
  have hQ := (ht.residual_le hD hd hm R).trans
    (leakage_price (Nat.cast_nonneg _) hm' ha hp hs hz hd _)
  apply (trial_bound J Δ h β u v B (forward m (m/2) G R) hy).trans
  rw [Nat.cast_mul, div_le_iff₀ (by positivity : (0:ℝ) < N*m)]
  refine (add_le_add hQ (mul_le_mul_of_nonneg_left hP (sq_nonneg _))).trans_eq ?_
  unfold expense
  ring

/-- Derives an eventually uniform finite-volume Lorentz bound along multiples
of `m`, choosing the waiting cutoff and volume threshold before fixing
temperature, direction, or positive Lorentz frequency. -/
theorem Typical.expense (ht : Typical p G) (hp : exp (-a*m) ≤ p) (hp' : p ≤ 1)
    (hm : 4 ≤ m) (ha : 0 < a) (hb : 1 ≤ b) (hh : ∀ i, |h i| ≤ W)
    (hg : ∀ N : ℕ, ∀ i ∈ range N, G i → ∃ U : Op (N*m),
      Rotation J Δ h (i*m) (i*m+m) (exp (-b)) U) :
    ∀ᶠ N : ℕ in atTop, ∀ β D : ℝ, 0 ≤ D →
      VarControl (energies (N*m) J Δ h) β (basis (N*m) J Δ h) D →
      ∀ u v : ℝ, u^2+v^2 = 1 → ∀ y : ℝ, 0 < y →
      F (spectrum J Δ h β u v (N*m)) y ≤
        price D (budget J Δ W b) a * XXZ.expense a b m y := by
  obtain ⟨R,hr⟩ := ht.prices ((exp_pos _).trans_le hp) hp' (exp_pos (-b*m))
  filter_upwards [hr, eventually_gt_atTop 0] with N hN hn β D hd hD u v hu y hy
  exact finite_expense hn hm ha hb hp hd hu hh hD (hg N) hN.1 hN.2.1 hN.2.2 hy

end XXZ
