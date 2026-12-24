module

public import XXZ.Pulses

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
variable {L a b : ℕ} {κ C D : ℝ} {A B K U V : Op L} {S : Set ℕ}

/-- Composes two orthogonal rotations so that `U` acts first and `V` second on observables via `Uᵀ A U`. -/
theorem rotate_seq (U V A : Op L) : rotate (U*V) A = rotate V (rotate U A) := by
  simp only [rotate,transpose_mul,mul_assoc]

theorem rotate_one (A : Op L) : rotate 1 A = A := by simp [rotate]

theorem heat_trans (hk : Kᵀ = -K) (t : ℝ) : (heat K t)ᵀ = heat (-K) t := by
  rw [heat,← Matrix.exp_transpose,transpose_smul,hk]
  rfl

theorem heat_trans_neg (hk : Kᵀ = -K) (t : ℝ) : (heat (-K) t)ᵀ = heat K t := by
  rw [← heat_trans hk,transpose_transpose]

theorem heat_orth (hk : Kᵀ = -K) (t : ℝ) : (heat (-K) t)ᵀ * heat (-K) t = 1 := by
  rw [heat_trans_neg hk,heat_inverse]

theorem heat_rotate (hk : Kᵀ = -K) (t : ℝ) (A : Op L) :
    rotate (heat (-K) t) A = evolve K A t := by rw [rotate,heat_trans_neg hk,evolve]

theorem norm_evolve (hk : Kᵀ = -K) (t : ℝ) (A : Op L) : ‖evolve K A t‖ ≤ ‖A‖ := by
  rw [← heat_rotate hk]
  exact norm_rotate_le (heat_orth hk _) _

theorem Local.heat (h : Local S K) (t : ℝ) : Local S (XXZ.heat K t) := (h.smul t).exponential

/-- A finite product of rotations. The parameter C adds the suprema
of the weighted site masses at successive stages. -/
inductive Travel (a b : ℕ) (κ : ℝ) : ℝ → Op L → Prop where
  | nil : Travel a b κ 0 1
  | step {C D : ℝ} {U K : Op L} (hu : Travel a b κ C U) (hk : Pulse a b κ D K) :
      Travel a b κ (C+D) (U * heat (-K) 1)

namespace Travel

theorem nonneg (h : Travel a b κ C U) : 0 ≤ C := by
  induction h with
  | nil => exact le_rfl
  | step _ hp ih => exact add_nonneg ih hp.nonneg

theorem pulse (h : Pulse a b κ C K) : Travel a b κ C (heat (-K) 1) := by
  simpa only [zero_add,one_mul] using (Travel.nil.step h)

theorem at_time (h : Travel a b κ C U) (hk : Pulse a b κ D K) {t : ℝ} (ht : |t| ≤ 1) :
    Travel a b κ (C+D) (U * heat (-K) t) := by
  simpa only [heat,one_smul,smul_neg] using h.step (hk.scale ht)

theorem append (h : Travel a b κ C U) (g : Travel a b κ D V) : Travel a b κ (C+D) (U*V) := by
  induction g with
  | nil => simpa using h
  | step _ hp ih => rw [← add_assoc,← mul_assoc]; exact ih.step hp

theorem transpose (h : Travel a b κ C U) : Travel a b κ C Uᵀ := by
  induction h with
  | nil => rw [transpose_one]; exact .nil
  | step _ hp ih =>
    rw [transpose_mul,heat_trans_neg hp.skew,add_comm]
    simpa only [neg_neg] using (pulse hp.neg).append ih

theorem loc (h : Travel a b κ C U) : Local (Set.Ico a b) U := by
  induction h with
  | nil => exact local_one
  | step _ hp ih => exact ih.mul (hp.loc.neg.heat _)

theorem orth (h : Travel a b κ C U) : Uᵀ * U = 1 := by
  induction h with
  | nil => simp
  | step _ hp ih =>
    rw [transpose_mul,mul_assoc,← mul_assoc _ _ (heat _ _),ih,one_mul,heat_orth hp.skew]

theorem inv (h : Travel a b κ C U) : U * Uᵀ = 1 := by
  simpa only [transpose_transpose] using h.transpose.orth

end Travel

end XXZ
