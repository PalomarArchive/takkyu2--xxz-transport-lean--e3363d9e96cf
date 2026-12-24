module

public import XXZ.Norms
public import XXZ.Variational

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A B U : Matrix ι ι ℝ}

theorem entry_le (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  have hn := l2_opNorm_mulVec A (EuclideanSpace.single j 1)
  have he := (PiLp.norm_apply_le _ i).trans hn
  change ‖(A *ᵥ Pi.single j (1:ℝ)) i‖ ≤ _ at he
  simpa [Matrix.mulVec_single_one, Real.norm_eq_abs] using he

def pinch (A : Matrix ι ι ℝ) := diagonal (diag A)

theorem pinch_le (A : Matrix ι ι ℝ) : ‖pinch A‖ ≤ ‖A‖ :=
  diag_le (norm_nonneg _) fun i => entry_le A i i

omit [Fintype ι] in
theorem pinch_add (A B : Matrix ι ι ℝ) : pinch (A+B) = pinch A + pinch B := by
  simp [pinch, diagonal_add]

omit [Fintype ι] in
theorem pinch_sub (A B : Matrix ι ι ℝ) : pinch (A-B) = pinch A - pinch B := by
  ext i j
  by_cases e : i = j <;> simp [pinch, e]

omit [Fintype ι] in
theorem pinch_sum {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    pinch (∑ i ∈ s, f i) = ∑ i ∈ s, pinch (f i) := by
  ext i j
  by_cases e : i = j <;> simp [pinch, e, Matrix.sum_apply]

theorem pinch_commute (A B : Matrix ι ι ℝ) : Commute (pinch A) (pinch B) := by
  change diagonal _ * diagonal _ = diagonal _ * diagonal _
  simp [diagonal_mul_diagonal, mul_comm]

omit [DecidableEq ι] in
theorem rotate_add (U A B : Matrix ι ι ℝ) :
    rotate U (A+B) = rotate U A + rotate U B := by
  simp only [rotate, mul_add, add_mul]

omit [DecidableEq ι] in
theorem rotate_smul (U A : Matrix ι ι ℝ) (c : ℝ) :
    rotate U (c • A) = c • rotate U A := by
  simp only [rotate, mul_smul_comm, smul_mul_assoc]

omit [DecidableEq ι] in
theorem rotate_sum (U : Matrix ι ι ℝ) {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    rotate U (∑ i ∈ s, f i) = ∑ i ∈ s, rotate U (f i) := by
  simp only [rotate, Finset.mul_sum, Finset.sum_mul]

theorem rotate_mul (hu : U * Uᵀ = 1) (A B : Matrix ι ι ℝ) :
    rotate U (A*B) = rotate U A * rotate U B := by
  simp only [rotate, mul_assoc]
  rw [← mul_assoc U, hu, one_mul]

theorem rotate_back (hu : U * Uᵀ = 1) (A : Matrix ι ι ℝ) : rotate Uᵀ (rotate U A) = A := by
  rw [rotate, transpose_transpose, rotate, ← mul_assoc, ← mul_assoc, hu, one_mul,
    mul_assoc, hu, mul_one]

theorem norm_rotate_le [Nonempty ι] (hu : Uᵀ * U = 1) (A : Matrix ι ι ℝ) :
    ‖rotate U A‖ ≤ ‖A‖ := by
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right
    (norm_mul_le _ _) (norm_nonneg U)).trans_eq ?_)
  rw [norm_tpose, norm_orthogonal hu, one_mul, mul_one]

def dephase (U A : Matrix ι ι ℝ) := rotate Uᵀ (pinch (rotate U A))

theorem dephase_add (U A B : Matrix ι ι ℝ) :
    dephase U (A + B) = dephase U A + dephase U B := by
  simp only [dephase, rotate_add, pinch_add]

theorem dephase_sum (U : Matrix ι ι ℝ) {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    dephase U (∑ i ∈ s, f i) = ∑ i ∈ s, dephase U (f i) := by
  simp only [dephase, rotate_sum, pinch_sum]

theorem dephase_fixed (hu : U * Uᵀ = 1) (hd : pinch (rotate U A) = rotate U A) :
    dephase U A = A := by rw [dephase, hd, rotate_back hu]

theorem dephase_le [Nonempty ι] (hu : Uᵀ * U = 1) (hv : U * Uᵀ = 1) (A : Matrix ι ι ℝ) :
    ‖dephase U A‖ ≤ ‖A‖ :=
  (norm_rotate_le (U := Uᵀ) (by simpa using hv) _).trans
    ((pinch_le _).trans (norm_rotate_le hu _))

theorem dephase_commute (hu : Uᵀ * U = 1) (A B : Matrix ι ι ℝ) :
    Commute (dephase U A) (dephase U B) := by
  have hut : Uᵀ * Uᵀᵀ = 1 := by simpa using hu
  change dephase U A * dephase U B = dephase U B * dephase U A
  simp only [dephase, ← rotate_mul hut, (pinch_commute (rotate U A) (rotate U B)).eq]

end

variable {L : ℕ} {S : Set ℕ} {U A : Op L}

theorem Local.pinch (h : Local S A) : Local S (XXZ.pinch A) :=
  local_diag _ (fun s t he => h.diag_eq s t he)

theorem Local.rotate (hu : Local S U) (ha : Local S A) : Local S (XXZ.rotate U A) :=
  (hu.transpose.mul ha).mul hu

theorem Local.dephase (hu : Local S U) (ha : Local S A) : Local S (XXZ.dephase U A) :=
  hu.transpose.rotate (hu.rotate ha).pinch

end XXZ
