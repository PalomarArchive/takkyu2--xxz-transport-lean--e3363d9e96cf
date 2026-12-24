module

public import XXZ.Order

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Unnormalized real bilinear pairing `Tr (Cᵀ * D * W)` with weight matrix `W`
on the right. -/
def pair (C D W : Matrix ι ι ℝ) := trace (Cᵀ * D * W)
def massAvg (C D W : Matrix ι ι ℝ) := (pair C C W + pair D D W)/2
def gram (S : Matrix ι ι ℝ) := S * Sᵀ

section
omit [DecidableEq ι]

variable (C D W H : Matrix ι ι ℝ)

theorem gram_psd : 0 ≤ gram W := by
  simpa [gram] using self_psd Wᵀ

theorem pair_add : pair C D (W + H) = pair C D W + pair C D H := by
  simp [pair, mul_add]

theorem pair_sub : pair C D (W - H) = pair C D W - pair C D H := by
  simp [pair, mul_sub]

theorem pair_smul (c : ℝ) : pair C D (c • W) = c * pair C D W := by
  simp only [pair, mul_smul_comm, trace_smul, smul_eq_mul]

theorem avg_add : massAvg C D (W + H) = massAvg C D W + massAvg C D H := by
  simp only [massAvg, pair_add]
  ring

theorem avg_sub : massAvg C D (W - H) = massAvg C D W - massAvg C D H := by
  simp only [massAvg, pair_sub]
  ring

theorem avg_smul (c : ℝ) : massAvg C D (c • W) = c * massAvg C D W := by
  simp only [massAvg, pair_smul]
  ring

theorem pair_trace : pair C D W = trace (D * W * Cᵀ) := by
  rw [trace_mul_cycle]
  rfl

theorem pair_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) : pair C C A ≤ pair C C B := by
  rw [pair_trace, pair_trace]
  exact trace_le (sandwich_le h C)

theorem pair_nonneg {A : Matrix ι ι ℝ} (h : 0 ≤ A) : 0 ≤ pair C C A := by
  simpa [pair] using pair_mono C h

theorem avg_mono {A B : Matrix ι ι ℝ} (h : A ≤ B) : massAvg C D A ≤ massAvg C D B :=
  div_le_div_of_nonneg_right (add_le_add (pair_mono C h) (pair_mono D h)) (by norm_num)

theorem avg_nonneg {A : Matrix ι ι ℝ} (h : 0 ≤ A) : 0 ≤ massAvg C D A :=
  div_nonneg (add_nonneg (pair_nonneg C h) (pair_nonneg D h)) (by norm_num)

theorem pair_symm {A : Matrix ι ι ℝ} (h : 0 ≤ A) : pair C D A = pair D C A := by
  rw [pair_trace, ← trace_transpose, transpose_mul, transpose_mul, transpose_transpose,
    psd_tpose h, ← mul_assoc, ← pair_trace]

theorem pair_abs {A : Matrix ι ι ℝ} (h : 0 ≤ A) : |pair C D A| ≤ massAvg C D A := by
  have l := pair_nonneg (C+D) h
  have r := pair_nonneg (C-D) h
  have e := pair_symm C D h
  unfold massAvg
  simp only [pair, transpose_add, transpose_sub, add_mul, sub_mul, mul_add, mul_sub, trace_add,
    trace_sub] at *
  rw [abs_le]
  constructor <;> linarith

theorem pair_shift : pair C D (H * W * Hᵀ) = pair (C*H) (D*H) W := by
  unfold pair
  rw [← mul_assoc _ _ Hᵀ, trace_mul_cycle, transpose_mul]
  simp [mul_assoc]

theorem avg_shift : massAvg C D (H * W * Hᵀ) = massAvg (C*H) (D*H) W := by
  simp only [massAvg,pair_shift]

theorem pair_gram : pair C D (gram H) = trace ((C*H)ᵀ * (D*H)) := by
  unfold pair gram
  rw [← mul_assoc _ _ Hᵀ, trace_mul_cycle, transpose_mul]
  simp [mul_assoc]

end

variable (X Y : Matrix ι ι ℝ) {A B : Matrix ι ι ℝ} {r s : ℝ}

theorem hs_mul_left (ha : ‖A‖ ≤ r) :
    trace ((A*X)ᵀ * (A*X)) ≤ r^2 * trace (Xᵀ * X) := by
  have h := trace_le (sandwich_le (mat_bound ha) Xᵀ)
  simpa only [transpose_mul, transpose_transpose, mul_assoc, smul_mul_assoc, one_mul,
    mul_smul_comm, trace_smul, smul_eq_mul] using h

theorem hs_mul_right (ha : ‖A‖ ≤ r) :
    trace ((X*A)ᵀ * (X*A)) ≤ r^2 * trace (Xᵀ * X) := by
  have h := hs_mul_left Xᵀ (A := Aᵀ) (r := r) (by rw [norm_tpose]; exact ha)
  rw [← transpose_mul, transpose_transpose, transpose_transpose,
    trace_mul_comm (X*A), trace_mul_comm X] at h
  exact h

theorem hs_two (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ s) :
    trace ((A*Y*B)ᵀ * (A*Y*B)) ≤ (r*s)^2 * trace (Yᵀ*Y) := by
  apply (hs_mul_right _ hb).trans
  exact (mul_le_mul_of_nonneg_left (hs_mul_left Y ha) (sq_nonneg s)).trans_eq (by ring)

theorem cross_bound (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ s) :
    |trace (Xᵀ * (A * Y * B))| ≤ r*s * ((trace (Xᵀ*X)+trace (Yᵀ*Y))/2) := by
  have hr := (norm_nonneg _).trans ha
  have hs := (norm_nonneg _).trans hb
  by_cases e : r = 0
  · rw [e] at ha
    simp [norm_le_zero_iff.mp ha, e]
  by_cases e' : s = 0
  · rw [e'] at hb
    simp [norm_le_zero_iff.mp hb, e']
  have hpos : 0 < r*s := mul_pos (lt_of_le_of_ne hr (Ne.symm e)) (lt_of_le_of_ne hs (Ne.symm e'))
  have h := pair_abs ((r*s) • X) (A*Y*B) (show (0:Matrix ι ι ℝ) ≤ 1 from zero_le_one)
  simp only [pair,massAvg,mul_one,transpose_smul,smul_mul_assoc,mul_smul_comm,trace_smul,
    smul_eq_mul,abs_mul,abs_of_pos hpos] at h
  apply le_of_mul_le_mul_left _ hpos
  nlinarith only [h,hs_two Y ha hb]


theorem pair_error (S : Matrix ι ι ℝ) (hY : Commute Y A) (ha : ‖A‖ ≤ r) (hb : ‖B‖ ≤ s) :
    |pair X Y (A*S*B*Sᵀ)| ≤ r*s * massAvg X Y (gram S) := by
  have e : pair X Y (A*S*B*Sᵀ) = trace ((X*S)ᵀ * (A*(Y*S)*B)) := by
    unfold pair
    rw [← mul_assoc _ _ Sᵀ, trace_mul_cycle, transpose_mul]
    simp only [mul_assoc]
    rw [← mul_assoc Y A, hY.eq, mul_assoc]
  rw [e, massAvg, pair_gram, pair_gram]
  exact cross_bound _ _ ha hb

theorem pair_error' [Nonempty ι] (S : Matrix ι ι ℝ) (hb : ‖B‖ ≤ s) :
    |pair X Y (S*B*Sᵀ)| ≤ s * massAvg X Y (gram S) := by
  simpa only [one_mul] using pair_error X Y S (Commute.one_right Y)
    (le_of_eq (norm_one (α := Matrix ι ι ℝ))) hb

end XXZ
