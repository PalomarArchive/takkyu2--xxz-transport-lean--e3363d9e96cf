module

public import XXZ.Confinement

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real

variable {L a b l r : ℕ} {κ : ℝ} {A U : Op L}

theorem escape_pow (κ : ℝ) (n : ℕ) : escape κ n = exp (-κ) ^ (n+1) := by
  rw [escape,← exp_nat_mul,Nat.cast_succ,mul_comm]

theorem escape_vanish (hk : 0 < κ) : Tendsto (escape κ) atTop (𝓝 0) := by
  simp only [show escape κ = fun n => exp (-κ)^(n+1) from funext (escape_pow κ)]
  exact (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by linarith)))

def shellStep (Y : ℕ → Op L) : ℕ → Op L
  | 0 => Y 0
  | n+1 => Y (n+1)-Y n

theorem shell_series (hk : 0 < κ) (A : Op L) {X : Op L} {Y : ℕ → Op L}
    (hb : ∀ n, ‖X-Y n‖ ≤ 1/2 * (escape κ n*‖A‖)) :
    HasSum (shellStep Y) X ∧
    ∀ n : ℕ, ‖shellStep Y (n+1)‖ ≤ exp (-κ)^(n+1)*‖A‖ := by
  have he := exp_lt_one_iff.mpr (show -κ < 0 by linarith)
  have h (n : ℕ) : ‖shellStep Y (n+1)‖ ≤ exp (-κ)^(n+1)*‖A‖ := by
    rw [shellStep]
    apply (norm_triangle _ X _).trans
    rw [norm_sub_rev (Y _)]
    apply (add_le_add (hb (n+1)) (hb n)).trans
    rw [escape_pow,escape_pow,pow_succ _ (n+1)]
    have hh := mul_le_of_le_one_right
      (show 0 ≤ exp (-κ)^(n+1)*‖A‖ by positivity) he.le
    linarith
  refine ⟨?_,h⟩
  have hy : Tendsto Y atTop (𝓝 X) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht := ((escape_vanish hk).mul_const ‖A‖).const_mul (1/2)
    rw [zero_mul,mul_zero] at ht
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by rw [norm_sub_rev]; exact hb n) ht
  rw [← hasSum_nat_add_iff' 1,sum_range_one]
  have hs := (summable_geometric_of_lt_one (exp_pos _).le he).mul_right (exp (-κ)*‖A‖)
  have hh := Summable.of_norm_bounded (f := fun n => shellStep Y (n+1)) hs
    (fun n => by rw [← mul_assoc,← pow_succ]; exact h n)
  rw [hh.hasSum_iff_tendsto_nat]
  simp only [shellStep,sum_range_sub]
  exact hy.sub_const _

theorem CloseLocal.spreads (h : CloseLocal a b κ U) (hk : 0 < κ) :
    Spreads a b (exp (-κ)) U := by
  intro l r A ha
  choose Y hl hn he using h l r A ha
  obtain ⟨hs,hb⟩ := shell_series hk A he
  refine ⟨_,hs,?_⟩
  intro n
  cases n with
  | zero => rw [pow_zero,one_mul]; exact ⟨hl _,hn _⟩
  | succ n =>
    exact ⟨(hl (n+1)).sub ((hl n).mono (grow_mono (Nat.le_succ _))),hb n⟩

theorem local_limit {S : Set ℕ} {Y : ℕ → Op L} (hy : Tendsto Y atTop (𝓝 A))
    (hl : ∀ n, Local S (Y n)) : Local S A :=
  (localAlgebra_closed L S).mem_of_tendsto hy (Eventually.of_forall hl)

theorem tpose_limit {V : ℕ → Op L} (hv : Tendsto V atTop (𝓝 U)) :
    Tendsto (fun n => (V n)ᵀ) atTop (𝓝 Uᵀ) :=
  (continuous_id'.matrix_transpose.tendsto U).comp hv

theorem rotation_limit {V : ℕ → Op L} (hv : Tendsto V atTop (𝓝 U)) (A : Op L) :
    Tendsto (fun n => rotate (V n) A) atTop (𝓝 (rotate U A)) :=
  ((tpose_limit hv).mul_const A).mul hv

theorem operator_subseq {C : ℝ} {V : ℕ → Op L} (hb : ∀ n, ‖V n‖ ≤ C) :
    ∃ U : Op L, ‖U‖ ≤ C ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (V ∘ φ) atTop (𝓝 U) := by
  have hs := isCompact_closedBall (0 : Op L) C
  obtain ⟨X,hX,φ,hφ,ht⟩ := hs.tendsto_subseq (x := V) fun n => by
    rw [Metric.mem_closedBall,dist_zero_right]; exact hb n
  rw [Metric.mem_closedBall,dist_zero_right] at hX
  exact ⟨X,hX,φ,hφ,ht⟩

theorem CloseLocal.limit {V : ℕ → Op L} (hv : Tendsto V atTop (𝓝 U))
    (h : ∀ n, CloseLocal a b κ (V n)) : CloseLocal a b κ U := by
  intro l r A ha j
  choose Y hl hn he using fun n => h n l r A ha j
  obtain ⟨X,hX,φ,hφ,ht⟩ := operator_subseq hn
  refine ⟨X,local_limit ht (fun n => hl _),hX,?_⟩
  exact le_of_tendsto (((rotation_limit hv A).comp hφ.tendsto_atTop).sub ht).norm
    (Eventually.of_forall fun n => he _)

end XXZ
