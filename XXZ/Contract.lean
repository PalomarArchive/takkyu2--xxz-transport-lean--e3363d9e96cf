module

public import XXZ.Pairing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L : ℕ} {C D P Q S Y G T W F U V : Op L}
  {i j k : ℕ} {s : Bool} {τ μ ε δ α : ℝ}

def mix (α τ μ : ℝ) := (1-α)*τ + α*μ

theorem mix_abs (ha : 0 ≤ α) (ha' : α ≤ 1) (ht : |τ| ≤ 1) (hm : |μ| ≤ 1) :
    |mix α τ μ| ≤ 1 := by
  unfold mix
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul, abs_of_nonneg ha, abs_of_nonneg (sub_nonneg.mpr ha')]
  nlinarith [mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr ha')]

/-- The common part is recentered using a fixed fraction α, even though
its actual weight can depend on the insertion. -/
theorem recenter (hcomp : α • W ≤ δ • U) (hμ : |μ-τ| ≤ ε)
    (h : |pair C D F - δ*μ*pair C D U - τ*(pair C D W - δ*pair C D U)| ≤
      ε * (massAvg C D W - δ*massAvg C D U)) :
    |pair C D F - mix α τ μ * pair C D W| ≤
      (1-α) * ε * massAvg C D W := by
  have e := pair_abs C D (sub_nonneg.mpr hcomp)
  rw [pair_sub, pair_smul, pair_smul, avg_sub, avg_smul, avg_smul] at e
  have g := mul_le_mul hμ e (abs_nonneg _) ((abs_nonneg _).trans hμ)
  rw [← abs_mul] at g
  rw [show pair C D F - mix α τ μ * pair C D W =
    (pair C D F - δ*μ*pair C D U - τ*(pair C D W - δ*pair C D U)) +
    (μ-τ) * (δ*pair C D U - α*pair C D W) by unfold mix; ring]
  exact (abs_add_le _ _).trans ((add_le_add h g).trans_eq (by ring))

theorem joint_exact (s : Bool)
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q)
    (he : Qᵀ = Q) (hn : Q ≠ 0)
    (hY : Local (Set.Ici k) Y) (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D)
    (hG : G = δ • (1 : Op L) + Tᵀ * T) :
    pair C D (proxy s (P*Q) G Y) =
      δ * (trace (Y * gram Q) / trace (gram Q)) * pair C D (gram (P*Q)) +
      pair (T*(D*P)ᵀ) (T*(C*P)ᵀ) (mark (!s) Q Y) := by
  rw [pair_proxy s G hp hq he hY hC hD, hG, pair_joint_add,
    pair_factor (!s) _ hp hq he hn hY hC hD, pair_joint]
  exact hC.transpose.commute (mark_local hq hY _)
    (by apply Set.disjoint_left.mpr; simp)

theorem joint_mass
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q)
    (he : Qᵀ = Q) (hn : Q ≠ 0)
    (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D)
    (hG : G = δ • (1 : Op L) + Tᵀ * T) :
    pair C D (P*Q*G*(P*Q)ᵀ) =
      δ * pair C D (gram (P*Q)) + pair (T*(D*P)ᵀ) (T*(C*P)ᵀ) (gram Q) := by
  simpa only [proxy_one, one_mul, div_self (gram_trace_pos hn).ne', mul_one, mark_one] using
    joint_exact false hp hq he hn local_one hC hD hG

theorem joint_cost
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q)
    (he : Qᵀ = Q) (hn : Q ≠ 0)
    (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D)
    (hG : G = δ • (1 : Op L) + Tᵀ * T) :
    massAvg (T*(D*P)ᵀ) (T*(C*P)ᵀ) (gram Q) =
    massAvg C D (P*Q*G*(P*Q)ᵀ) - δ*massAvg C D (gram (P*Q)) := by
  unfold massAvg
  rw [joint_mass hp hq he hn hC hC hG, joint_mass hp hq he hn hD hD hG]
  ring

def expected (Q Y : Op L) := trace (Y * gram Q) / trace (gram Q)

theorem expected_le (Q : Op L) (hn : Q ≠ 0) (hy : ‖Y‖ ≤ 1) :
    |expected Q Y| ≤ 1 := by
  rw [expected, abs_div, abs_of_pos (gram_trace_pos hn), div_le_one (gram_trace_pos hn)]
  exact trace_gram_le Q hy

theorem Blend.shrink (h : Blend j Q Y (!s) τ ε)
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q) (he : Qᵀ = Q) (hn : Q ≠ 0)
    (hY : Local (Set.Ici k) Y) (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D)
    (hkj : k ≤ j) (hT : Local (Set.Iio j) T) (hG : G = δ • (1 : Op L) + Tᵀ * T)
    (hα : α • (P*Q*G*(P*Q)ᵀ) ≤ δ • gram (P*Q)) :
    |pair C D (proxy s (P*Q) G Y) - mix α τ (expected Q Y) * pair C D (P*Q*G*(P*Q)ᵀ)| ≤
      (1-α)*ε * massAvg C D (P*Q*G*(P*Q)ᵀ) := by
  apply recenter hα (h.test he hn)
  rw [joint_exact s hp hq he hn hY hC hD hG, joint_mass hp hq he hn hC hD hG, add_sub_cancel_left,
    add_sub_cancel_left, ← joint_cost hp hq he hn hC hD hG]
  exact h _ _ (hT.mul ((hD.mul hp).transpose.mono (Set.Iio_subset_Iio hkj)))
    (hT.mul ((hC.mul hp).transpose.mono (Set.Iio_subset_Iio hkj)))

end XXZ
