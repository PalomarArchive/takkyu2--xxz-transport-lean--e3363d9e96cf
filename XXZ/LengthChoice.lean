module

public import XXZ.Occurrence

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {J Δ W x w t lam : ℝ} {d k K : ℕ}

def disorderLog (J Δ W : ℝ) := log (W / coupling J Δ)

theorem big_exp : 100000000 ≤ exp 4096 := by
  have he := exp_integer (n := 20)
  norm_num at he
  exact le_trans (b := exp 20) (by exact le_trans (by norm_num) he)
    (exp_le_exp.mpr (by norm_num))

theorem scales (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W) :
    Scales J Δ W := by
  obtain ⟨hg,hp,_⟩ := strong_parameters hj hw
  have h₁ := (mul_le_mul_of_nonneg_left big_exp hg.le).trans hw
  have h₂ : |J|/2 ≤ coupling J Δ := le_add_of_nonneg_right (by positivity)
  have h₃ : |Δ|/4 ≤ coupling J Δ := le_add_of_nonneg_left (by positivity)
  have hJ := left_ne_zero_of_mul hj
  refine ⟨hj,hw,hp,by linarith only [h₁,hg],by linarith only [h₁,hg],
    div_pos (abs_pos.mpr hJ) (by positivity),?_,?_⟩
  · rw [hopping,div_le_iff₀ (by positivity : (0:ℝ) < 2*W)]
    linarith only [h₁,h₂]
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
  linarith only [h₁,h₃,hg]

theorem Scales.log_lower (hs : Scales J Δ W) : 4096 ≤ disorderLog J Δ W := by
  have hg := (strong_parameters hs.interacting hs.strong).1
  rw [disorderLog,le_log_iff_exp_le (div_pos hs.positive hg),le_div_iff₀ hg,mul_comm]
  exact hs.strong

theorem Scales.hop_le (hs : Scales J Δ W) : hopping J W ≤ exp (-disorderLog J Δ W) := by
  have hg := (strong_parameters hs.interacting hs.strong).1
  have hw := hs.positive
  rw [disorderLog,exp_neg,exp_log (div_pos hw hg),inv_div,hopping,show |J|/(2*W) = |J|/2/W by field_simp]
  exact div_le_div_of_nonneg_right (show |J|/2 ≤ coupling J Δ by unfold coupling; exact le_add_of_nonneg_right (by positivity)) hw.le

theorem Scales.cost_bound (hs : Scales J Δ W) : cost J Δ W ≤ 1/1000 := by
  have he := (strong_parameters hs.interacting hs.strong).2.2.2.1
  apply he.trans
  rw [exp_neg,← one_div]
  have h := exp_integer (n := 8)
  norm_num at h
  exact one_div_le_one_div_of_le (by norm_num) ((le_trans (by norm_num) h))

theorem exponential_size (hl : 4096 ≤ lam) (hk : 1 ≤ K) (hw : 0 < w) (hw' : w ≤ 1) :
    ∃ k : ℕ, K ≤ k ∧ (k:ℝ) ≤ -log w / lam + (K+1:ℝ) ∧ exp (-lam*k) ≤ w/64 := by
  have hl' : 0 < lam := by linarith
  let a := -log w / lam
  have ha : 0 ≤ a := div_nonneg (neg_nonneg.mpr (log_nonpos hw.le hw')) hl'.le
  refine ⟨⌈a⌉₊+K,by omega,?_,?_⟩
  · rw [Nat.cast_add]
    change _ ≤ a + _
    linarith only [Nat.ceil_lt_add_one ha]
  have hb := (div_le_iff₀ hl').mp (show -log w / lam ≤ (⌈a⌉₊:ℝ) from Nat.le_ceil _)
  have hK : (1:ℝ) ≤ K := by exact_mod_cast hk
  have hc := mul_le_mul hl hK zero_le_one hl'.le
  calc
    _ ≤ exp (log w - 4096) := by
      rw [exp_le_exp,Nat.cast_add]; linarith only [hb,hc]
    _ = w / exp 4096 := by rw [exp_sub,exp_log hw]
    _ ≤ _ := div_le_div_of_nonneg_left hw.le (by norm_num) (by linarith only [big_exp])

theorem distance_choice (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 < x) (hx' : x < t^7)
    (hs : t^k ≤ x/256) :
    ∃ d : ℕ, 8 ≤ d ∧ d ≤ k ∧ t*x/256 ≤ t^d ∧ t^d ≤ x/256 := by
  have h : ∃ j : ℕ, t^j ≤ x/256 := ⟨k,hs⟩
  let d := Nat.find h
  have hd : t^d ≤ x/256 := Nat.find_spec h
  have h₀ : 8 ≤ d := by
    by_contra! hn
    linarith only [pow_le_pow_of_le_one ht.le ht' (by omega : d ≤ 7),hd,hx,hx']
  have h₁ : x/256 < t^(d-1) := lt_of_not_ge (Nat.find_min h (by change d-1 < d; omega))
  refine ⟨d,h₀,Nat.find_min' h hs,?_,hd⟩
  have h₂ := mul_le_mul_of_nonneg_left h₁.le ht.le
  rw [← pow_succ',show d-1+1=d by omega] at h₂
  exact (le_of_eq (by ring : t*x/256 = t*(x/256))).trans h₂

end Band

end XXZ
