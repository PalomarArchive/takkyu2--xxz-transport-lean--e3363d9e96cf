module

public import XXZ.Pinching

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L : ℕ}

def localAlgebra (L : ℕ) (S : Set ℕ) : StarSubalgebra ℝ (Op L) where
  carrier := {A | Local S A}
  add_mem' := fun h₁ h₂ => Local.add h₁ h₂
  mul_mem' := fun h₁ h₂ => Local.mul h₁ h₂
  zero_mem' := local_zero
  one_mem' := local_one
  algebraMap_mem' := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact local_one.smul r
  star_mem' := fun {A} hA => by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    exact Local.transpose hA

instance localAlgebra_closed (L : ℕ) (S : Set ℕ) : IsClosed (localAlgebra L S : Set (Op L)) :=
  (localAlgebra L S).toSubalgebra.toSubmodule.isClosed_of_finiteDimensional

theorem Local.exponential {S : Set ℕ} {A : Op L} (h : Local S A) :
    Local S (NormedSpace.exp A) :=
  NormedSpace.exp_mem (R := ℝ) (s := localAlgebra L S) (localAlgebra_closed _ _) h

theorem Local.root {S : Set ℕ} {A : Op L} (h : Local S A) (hp : 0 ≤ A) :
    Local S (CFC.sqrt A) := by
  rw [CFC.sqrt_eq_real_sqrt _ hp]
  exact cfcₙ_mem (𝕜' := ℝ) (s := localAlgebra L S) Real.sqrt h

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℝ} {M : ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem psd_tpose (ha : 0 ≤ A) : Aᵀ = A := by
  simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using ha.posSemidef.isHermitian

omit [DecidableEq ι] in
theorem self_psd (A : Matrix ι ι ℝ) : 0 ≤ Aᵀ * A := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (posSemidef_conjTranspose_mul_self A).nonneg

omit [DecidableEq ι] in
theorem sq_vec (x : ι → ℝ) :
    ‖(EuclideanSpace.equiv ι ℝ).symm x‖^2 = x ⬝ᵥ x := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

theorem mat_bound (ha : ‖A‖ ≤ M) :
    Aᵀ * A ≤ M^2 • (1 : Matrix ι ι ℝ) := by
  apply Matrix.le_iff.mpr
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul]
  intro x
  have h := (l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℝ).symm x)).trans
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have he := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, sq_vec, sq_vec] at he
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact sub_nonneg.mpr he

theorem mat_lower (hi : A * B = 1) (hb : ‖B‖ ≤ M) (hm : 0 < M) :
    M⁻¹^2 • (1 : Matrix ι ι ℝ) ≤ A * Aᵀ := by
  have h := (Matrix.le_iff.mp (mat_bound (A := Bᵀ) (M := M)
    (by simpa only [norm_tpose] using hb))).mul_mul_conjTranspose_same A
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, mul_sub, sub_mul, ← mul_assoc,
    hi, one_mul, ← transpose_mul, hi, transpose_one, mul_smul_comm, mul_one, smul_mul_assoc] at h
  have e := h.smul (sq_nonneg M⁻¹)
  rw [smul_sub, smul_smul, ← mul_pow, inv_mul_cancel₀ hm.ne', one_pow, one_smul] at e
  exact Matrix.le_iff.mpr e

omit [DecidableEq ι] in
theorem trace_nonneg (ha : 0 ≤ A) : 0 ≤ trace A := ha.posSemidef.trace_nonneg

omit [DecidableEq ι] in
theorem trace_le (h : A ≤ B) : trace A ≤ trace B := by
  simpa [trace_sub] using trace_nonneg (sub_nonneg.mpr h)

omit [DecidableEq ι] in
theorem sandwich_le (h : A ≤ B) (X : Matrix ι ι ℝ) :
    X * A * Xᵀ ≤ X * B * Xᵀ := by
  have he := (Matrix.le_iff.mp h).mul_mul_conjTranspose_same X
  rwa [Matrix.le_iff, ← sub_mul, ← mul_sub, ← conjTranspose_eq_transpose_of_trivial]

end

theorem Local.split_psd {S : Set ℕ} {A : Op L} (ha : Local S A) (hp : 0 ≤ A) :
    ∃ T : Op L, Local S T ∧ Tᵀ * T = A := by
  refine ⟨CFC.sqrt A, ha.root hp, ?_⟩
  rw [psd_tpose (CFC.sqrt_nonneg _), CFC.sqrt_mul_sqrt_self _ hp]

end XXZ
