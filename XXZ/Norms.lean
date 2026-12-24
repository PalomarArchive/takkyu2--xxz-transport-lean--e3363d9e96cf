module

public import XXZ.Segments

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} {a b : ℝ}

theorem norm_tpose (C : Matrix ι ι ℝ) : ‖Cᵀ‖ = ‖C‖ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose C

theorem norm_orthogonal [Nonempty ι] (h : Aᵀ * A = 1) : ‖A‖ = 1 := by
  have e := l2_opNorm_conjTranspose_mul_self A
  rw [conjTranspose_eq_transpose_of_trivial, h, norm_one] at e
  nlinarith [norm_nonneg A]

theorem diag_le {d : ι → ℝ} (ha : 0 ≤ a) (hd : ∀ i, |d i| ≤ a) : ‖diagonal d‖ ≤ a := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg ha]
  simpa [Real.norm_eq_abs] using hd

theorem smul_le {c : ℝ} (hc : |c| ≤ a) (hB : ‖B‖ ≤ b) :
    ‖c • B‖ ≤ a * b := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hc hB (norm_nonneg _) ((abs_nonneg _).trans hc)

theorem sum_le_pair (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖A+B‖ ≤ a+b := (norm_add_le _ _).trans (add_le_add hA hB)

theorem norm_comm (hA : ‖A‖ ≤ a) (hB : ‖B‖ ≤ b) :
    ‖liouv A B‖ ≤ 2 * a * b := by
  have hab := (norm_mul_le A B).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))
  have hba := (norm_mul_le B A).trans
    (mul_le_mul hB hA (norm_nonneg _) ((norm_nonneg _).trans hB))
  refine (norm_sub_le _ _).trans ((add_le_add hab hba).trans_eq ?_)
  ring

end

variable {L : ℕ}

theorem norm_spin (L x : ℕ) : ‖spin L x‖ ≤ 1/2 := by
  apply diag_le (by norm_num)
  intro s
  unfold zval
  split_ifs <;> norm_num

theorem exchange_sq (a b : Fin L) : exchange a b * exchange a b = 1 := by
  ext s t
  have he : s ∘ Equiv.swap a b ∘ Equiv.swap a b = s := by ext; simp
  rw [Matrix.mul_apply, sum_eq_single_of_mem (s ∘ Equiv.swap a b) (mem_univ _)]
  · simp [exchange, Function.comp_assoc, he, Matrix.one_apply]
  · intro u _ hu
    simp [exchange, Ne.symm hu]

theorem norm_exchange (a b : Fin L) : ‖exchange a b‖ = 1 := by
  apply norm_orthogonal
  rw [exchange_transpose, exchange_sq]

def unlike (a b : Fin L) (s : Config L) : ℝ := if s a = s b then 0 else 1

theorem swap_fixed (s : Config L) (a b : Fin L) (hs : s a = s b) :
    s ∘ Equiv.swap a b = s := by
  funext i
  by_cases h : i = a
  · simp [h, hs]
  by_cases h' : i = b
  · simp [h', hs]
  simp [Equiv.swap_apply_of_ne_of_ne h h']

theorem split_exchange (a b : Fin L) :
    exchange a b = diagonal (unlike a b) * exchange a b +
      diagonal (fun s => 1 - unlike a b s) := by
  ext s t
  rw [Matrix.add_apply, diagonal_mul, diagonal_apply]
  by_cases e : s a = s b
  · simp [unlike, e, exchange, swap_fixed _ _ _ e]
  · simp [unlike, e]

theorem norm_flipflop (a b : Fin L) :
    ‖diagonal (unlike a b) * exchange a b‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ?_
  rw [norm_exchange, mul_one]
  apply diag_le (by norm_num)
  intro i
  unfold unlike
  split <;> norm_num

variable (J Δ : ℝ)

theorem decompose_link {k : ℕ} (hk : 0 < k) (hl : k < L) :
    let a : Fin L := ⟨k-1, by omega⟩
    let b : Fin L := ⟨k,hl⟩
    link L J Δ k =
      (J/2) • (diagonal (unlike a b) * exchange a b) +
      diagonal (fun s => Δ * zval s (k-1) * zval s k) := by
  intro a b
  conv_lhs => rw [link, dite_eq_left ⟨hk,hl⟩, split_exchange, smul_add, add_assoc]
  congr 1
  ext s t
  by_cases e : s = t
  · subst t
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply_eq, unlike,
      zval, dite_eq_left (show k - 1 < L by omega), dite_eq_left hl]
    cases s ⟨k-1, by omega⟩ <;> cases s ⟨k,hl⟩ <;> norm_num <;> ring
  · simp [diagonal_apply_ne _ e]

theorem coupling_nonneg : 0 ≤ coupling J Δ := by unfold coupling; positivity

theorem norm_link (L k : ℕ) : ‖link L J Δ k‖ ≤ coupling J Δ := by
  by_cases hh : 0 < k ∧ k < L
  · rw [decompose_link J Δ hh.1 hh.2]
    have hf := smul_le (le_refl |J/2|) (norm_flipflop
      (⟨k-1, by omega⟩ : Fin L) ⟨k,hh.2⟩)
    rw [mul_one, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)] at hf
    apply sum_le_pair hf
    apply diag_le (by positivity)
    intro s
    rw [abs_mul, abs_mul]
    have hz (x : ℕ) : |zval s x| ≤ 1/2 := by unfold zval; split_ifs <;> norm_num
    calc
      _ ≤ |Δ| * (1/2) * (1/2) := by gcongr <;> apply hz
      _ = _ := by ring
  · rw [link, dite_eq_right hh, norm_zero]
    exact coupling_nonneg J Δ

def strength (J Δ W : ℝ) := W/2 + coupling J Δ
def magnitude (J Δ W u v : ℝ) := |u| * (1/2) + |v| * strength J Δ W
def width (J Δ W : ℝ) := 1/2 + strength J Δ W

variable {W u v : ℝ} {h : ℕ → ℝ}

theorem strength_nonneg (hw : 0 ≤ W) : 0 ≤ strength J Δ W :=
  add_nonneg (by positivity) (coupling_nonneg J Δ)

theorem magnitude_nonneg (hw : 0 ≤ W) : 0 ≤ magnitude J Δ W u v :=
  add_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (strength_nonneg J Δ hw))

theorem width_pos (hw : 0 ≤ W) : 0 < width J Δ W :=
  add_pos_of_pos_of_nonneg (by norm_num) (strength_nonneg J Δ hw)

theorem unit_abs (he : u^2 + v^2 = 1) : |u| ≤ 1 ∧ |v| ≤ 1 := by
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

theorem magnitude_le (hw : 0 ≤ W) (he : u^2+v^2 = 1) : magnitude J Δ W u v ≤ width J Δ W := by
  have hu := unit_abs he
  have := strength_nonneg J Δ hw
  unfold magnitude width
  nlinarith [hu.1,hu.2]

theorem norm_cell (L x : ℕ) (hh : |h x| ≤ W) :
    ‖cell L J Δ h x‖ ≤ strength J Δ W := by
  unfold strength
  rw [div_eq_mul_one_div W]
  exact sum_le_pair (smul_le hh (norm_spin _ _)) (norm_link _ _ _ _)

theorem norm_density (L x : ℕ) (hh : |h x| ≤ W) :
    ‖density L J Δ h u v x‖ ≤ magnitude J Δ W u v := by
  have e := smul_le (le_refl |(1:ℝ)/2|) (sum_le_pair (norm_link J Δ L x) (norm_link J Δ L (x+1)))
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      show 1/2 * (coupling J Δ + coupling J Δ) = coupling J Δ by ring] at e
  unfold magnitude strength
  rw [div_eq_mul_one_div W]
  exact sum_le_pair (smul_le le_rfl (norm_spin _ _))
    (smul_le le_rfl (sum_le_pair (smul_le hh (norm_spin _ _)) e))

theorem norm_cut (L k : ℕ) (hh : ∀ x, |h x| ≤ W) :
    ‖cutCurrent L J Δ h u v k‖ ≤ 2 * coupling J Δ * magnitude J Δ W u v := by
  have hr : ‖h k • spin L k + link L J Δ (k+1)‖ ≤ strength J Δ W := by
    unfold strength
    rw [div_eq_mul_one_div W]
    exact sum_le_pair (smul_le (hh _) (norm_spin _ _)) (norm_link _ _ _ _)
  have hs := norm_link J Δ L k
  refine (sum_le_pair (smul_le le_rfl (norm_comm hs (norm_spin L (k-1))))
    (smul_le le_rfl (smul_le le_rfl (sum_le_pair (norm_comm hs (norm_cell J Δ L (k-1) (hh _)))
      (norm_comm hr hs))))).trans_eq ?_
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  unfold magnitude
  ring

theorem norm_current {k : ℕ} (hk : k ≤ L) (hh : ∀ x, |h x| ≤ W) :
    ‖current (H L J Δ h) (density L J Δ h u v) k‖ ≤
      2 * coupling J Δ * magnitude J Δ W u v := by
  have hn := norm_cut (u := u) (v := v) J Δ L k hh
  by_cases e : k = 0
  · rw [e, current_zero, norm_zero]
    exact (norm_nonneg _).trans hn
  rcases hk.eq_or_lt with he|he
  · rw [he, current_end, norm_zero]
    exact (norm_nonneg _).trans hn
  rw [current_eq J Δ h u v (by omega) he]
  exact hn

theorem norm_segM {a b : ℕ} : ‖segM L a b‖ ≤ ((b-a:ℕ):ℝ) * (1/2) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => norm_spin L i)).trans_eq ?_)
  simp [Finset.sum_const]

theorem norm_segH {a b : ℕ} (hab : a < b) (hh : ∀ x, |h x| ≤ W) :
    ‖segH L J Δ h a b‖ ≤ ((b-a:ℕ):ℝ) * strength J Δ W := by
  rw [segH_first J Δ h hab]
  have hz : ‖h a • spin L a‖ ≤ strength J Δ W := by
    apply (smul_le (hh _) (norm_spin _ _)).trans
    unfold strength
    linarith [coupling_nonneg J Δ]
  refine (sum_le_pair hz ((norm_sum_le _ _).trans (sum_le_sum
    (fun i _ => norm_cell J Δ L i (hh i))))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show b-a = b-(a+1)+1 by omega]
  push_cast
  ring

theorem norm_charge {a b : ℕ} (hab : a < b) (hh : ∀ x, |h x| ≤ W) :
    ‖charge L J Δ h u v a b‖ ≤ ((b-a:ℕ):ℝ) * magnitude J Δ W u v := by
  refine (sum_le_pair (smul_le le_rfl norm_segM)
    (smul_le le_rfl (norm_segH J Δ hab hh))).trans_eq ?_
  unfold magnitude
  ring

theorem norm_left {a k b : ℕ} (ha : a < k) (hb : k < b) (hh : ∀ x, |h x| ≤ W) :
    ‖leftPart L J Δ h u v a k‖ ≤ ((b-a:ℕ):ℝ) * magnitude J Δ W u v := by
  have hw := (abs_nonneg _).trans (hh k)
  have e : ‖v • ((1/2 : ℝ) • link L J Δ k)‖ ≤ magnitude J Δ W u v := by
    apply (smul_le le_rfl (smul_le le_rfl (norm_link J Δ L k))).trans
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (abs_nonneg v))
    unfold strength
    linarith [coupling_nonneg J Δ]
  apply (sum_le_pair (norm_charge J Δ ha hh) e).trans
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k-a+1 ≤ b-a by omega))
    (magnitude_nonneg J Δ hw)

end XXZ
