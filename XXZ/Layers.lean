module

public import XXZ.Imaginary
public import XXZ.Restore

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
open Real

variable {L : ℕ}

/-- Layered family of interval Hamiltonians `X n` and `Y n` differing at a
fixed central bond, such that adding one outer layer shifts both by the same
local perturbation. -/
structure Layered (X Y : ℕ → Op L) (a d : ℝ) : Prop where
  base : 0 ≤ a
  cost : 0 ≤ d
  size : ∀ n, ‖X n‖ + ‖Y n‖ ≤ a*(n+1:ℝ)
  step : ∀ n, ∃ V, X n = X (n+1) + V ∧ Y n = Y (n+1) + V ∧ 2*‖V‖ ≤ d ∧
    ∀ j, n = j+1 → Commute V (X j) ∧ Commute V (Y j)

def pulse (X Y : ℕ → Op L) (t : ℝ) (n : ℕ) := changeG (X n) (Y n) t

def layer (f : ℕ → Op L) : ℕ → Op L
  | 0 => f 0
  | n+1 => f (n+1) - f n

variable {X Y : ℕ → Op L} {a d t T : ℝ}

theorem Layered.flip (h : Layered X Y a d) : Layered Y X a d := by
  refine ⟨h.base,h.cost,fun i => by rw [add_comm]; exact h.size i,?_⟩
  intro i
  obtain ⟨V,hx,hy,hv,hc⟩ := h.step i
  exact ⟨V,hy,hx,hv,fun j e => (hc j e).symm⟩

theorem layer_sum (f : ℕ → Op L) (n : ℕ) :
    ∑ i ∈ range (n+1), layer f i = f n := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    rw [sum_range_succ, ih, layer]
    abel

theorem Layered.increment (h : Layered X Y a d) (n : ℕ) (ht : 0 ≤ t) :
    ‖layer (pulse X Y t) n‖ ≤ layerCost a d n t := by
  induction n generalizing t with
  | zero =>
    have he := h.size 0
    simp only [Nat.cast_zero,zero_add,mul_one] at he
    simpa [layerCost,layer,pulse] using changeG_le (X 0) (Y 0) t ht he
  | succ n ih =>
    obtain ⟨V,hx,hy,hv,hc⟩ := h.step n
    rw [layer, norm_sub_rev, pulse, pulse, hx, hy]
    apply duhamel_le _ _ _ _ h.base h.cost ht (h.size _)
    intro s hs
    rw [← hx, ← hy]
    have hr : liouv V (changeG (X n) (Y n) s) = liouv V (layer (pulse X Y s) n) := by
      cases n with
      | zero => rfl
      | succ j =>
        obtain ⟨h₁,h₂⟩ := hc j rfl
        have hz : liouv V (pulse X Y s j) = 0 :=
          sub_eq_zero.mpr (Commute.mul_right (h₁.smul_right s).exp_right
            (h₂.neg_right.smul_right s).exp_right).eq
        rw [layer,liouv_sub,hz,sub_zero]
        rfl
    rw [hr]
    refine (norm_comm le_rfl (ih hs)).trans ?_
    exact mul_le_mul_of_nonneg_right hv ((norm_nonneg _).trans (ih hs))

def restoration (a d T : ℝ) := exp (a*T) * exp (2*exp (a*T)*d*T)

theorem restoration_one (ha : 0 ≤ a) (hd : 0 ≤ d) (hT : 0 ≤ T) :
    1 ≤ restoration a d T :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity))
    (one_le_exp_iff.mpr (by positivity))

theorem layer_exp (a d t : ℝ) (n : ℕ) :
    2^n * layerCost a d n t =
      exp (a*t) * ((2*exp (a*t)*d*t)^n / n.factorial) := by
  unfold layerCost
  rw [show a * (n+1:ℝ) * t = a*t + (n:ℝ)*(a*t) by ring, exp_add, exp_nat_mul]
  simp only [mul_pow]
  ring

theorem layer_total (ha : 0 ≤ a) (hd : 0 ≤ d) (ht : 0 ≤ t) (ht' : t ≤ T) (w : Finset ℕ) :
    ∑ i ∈ w, 2^i * layerCost a d i t ≤ restoration a d T := by
  simp only [layer_exp, ← Finset.mul_sum]
  have hs := factorial_series (2*exp (a*t)*d*t)
  have he := hs.summable.sum_le_tsum w (fun _ _ => by positivity)
  rw [hs.tsum_eq] at he
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  unfold restoration
  gcongr

theorem Layered.tail (h : Layered X Y a d) (ht : 0 ≤ t) (ht' : t ≤ T)
    (k : ℕ) (w : Finset ℕ) (hw : ∀ i ∈ w, k ≤ i) :
    ‖∑ i ∈ w, layer (pulse X Y t) i‖ ≤ restoration a d T * (1/2)^k := by
  rw [one_div,inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity : (0:ℝ)<2^k),
    mul_comm, ← norm_smul_of_nonneg (by positivity : (0:ℝ) ≤ 2^k), Finset.smul_sum]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (layer_total h.base h.cost ht ht' w)
  apply sum_le_sum
  intro i hi
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hw i hi))
    (h.increment i ht) (norm_nonneg _) (by positivity)

theorem Layered.bound (h : Layered X Y a d) (ht : 0 ≤ t) (ht' : t ≤ T) (m : ℕ) :
    ‖pulse X Y t m‖ ≤ restoration a d T := by
  simpa only [layer_sum, pow_zero, mul_one] using h.tail ht ht' 0 (range (m+1))
    (fun _ _ => Nat.zero_le _)

theorem Layered.stable (h : Layered X Y a d) (ht : 0 ≤ t) (ht' : t ≤ T) (m : ℕ) :
    Stable (restoration a d T) (pulse X Y t m) :=
  ⟨h.bound ht ht' m,pulse Y X t m, changeG_inv _ _ _, h.flip.bound ht ht' m⟩

theorem Layered.close (h : Layered X Y a d) (ht : 0 ≤ t) (ht' : t ≤ T)
    {m n : ℕ} (hm : n ≤ m) :
    ‖pulse X Y t m - pulse X Y t n‖ ≤ restoration a d T * (1/2)^n := by
  have he := h.tail ht ht' n (Ico (n+1) (m+1))
    (fun i hi => Nat.le_of_succ_le (mem_Ico.mp hi).1)
  rw [sum_Ico_eq_sub _ (Nat.succ_le_succ hm), layer_sum, layer_sum] at he
  exact he

end XXZ
