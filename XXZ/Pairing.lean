module

public import XXZ.TraceBound

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L : ℕ}

def mark (s : Bool) (S Y : Op L) := if s then S * Y * Sᵀ else Y * gram S

/-- A left insertion may be any real matrix CᵀD. Its quadratic cost has
the same Gibbs weight for the two possible placements of Y. -/
def Blend (m : ℕ) (S Y : Op L) (s : Bool) (τ ε : ℝ) :=
  ∀ C D : Op L, Local (Set.Iio m) C → Local (Set.Iio m) D →
    |pair C D (mark s S Y) - τ * pair C D (gram S)| ≤ ε * massAvg C D (gram S)

variable {C D P Q Y S T G F : Op L} {i j k : ℕ} {s : Bool} {τ ε : ℝ}

theorem mark_local {E : Set ℕ} (hs : Local E S) (hy : Local E Y) (s : Bool) :
    Local E (mark s S Y) := by
  unfold mark
  split
  · exact (hs.mul hy).mul hs.transpose
  · exact hy.mul (hs.mul hs.transpose)

@[simp] theorem mark_one (s : Bool) (S : Op L) : mark s S 1 = gram S := by
  simp [mark,gram]

theorem mark_bound (s : Bool) (hc : Commute D Y) (hy : ‖Y‖ ≤ 1) :
    |pair C D (mark s S Y)| ≤ massAvg C D (gram S) := by
  cases s
  · have e := pair_error C D S hc hy (le_of_eq (norm_one (α := Op L)))
    simpa [mark, gram, mul_assoc] using e
  · simpa [mark] using pair_error' C D S hy

theorem trace_mark (s : Bool) (S Y : Op L) : trace (mark s S Y) = trace (Y * (Sᵀ*S)) ∨
    trace (mark s S Y) = trace (Y * gram S) := by
  cases s
  · exact .inr rfl
  · left
    change trace (S * Y * Sᵀ) = _
    rw [mul_assoc, trace_mul_comm, mul_assoc]

theorem trace_mark_eq (s : Bool) (hs : Sᵀ = S) (Y : Op L) :
    trace (mark s S Y) = trace (Y * gram S) := by
  rcases trace_mark s S Y with he|he
  · simpa only [hs,gram] using he
  · exact he

theorem trace_gram_le (S : Op L) (hy : ‖Y‖ ≤ 1) :
    |trace (Y * gram S)| ≤ trace (gram S) := by
  simpa [pair,massAvg,mark,add_halves,add_div] using
    mark_bound (C := (1:Op L)) (S := S) false (Commute.one_left _) hy

theorem gram_trace_pos (h : S ≠ 0) : 0 < trace (gram S) := by
  have ht := trace_nonneg (gram_psd S)
  apply lt_of_le_of_ne ht
  intro e
  have h₀ := (gram_psd S).posSemidef.trace_eq_zero_iff.mp e.symm
  have hh := l2_opNorm_conjTranspose_mul_self Sᵀ
  unfold gram at h₀
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, h₀, norm_zero,
    norm_tpose] at hh
  exact (mul_ne_zero (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr h)) hh.symm

theorem Blend.test (hb : Blend i S Y s τ ε) (hs : Sᵀ = S) (hn : S ≠ 0) :
    |trace (Y * gram S) / trace (gram S) - τ| ≤ ε := by
  have hp := gram_trace_pos hn
  have e := hb _ _ local_one local_one
  simp only [pair,massAvg,transpose_one,one_mul,add_div,add_halves,trace_mark_eq s hs] at e
  rw [div_sub' hp.ne', mul_comm (trace (gram S)) τ, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact e

theorem Blend.base (i j : ℕ) (hij : i ≤ j) (S : Op L) (s : Bool)
    (hY : Local (Set.Ici j) Y) (hy : ‖Y‖ ≤ 1) : Blend i S Y s 0 1 := by
  intro C D _ hD
  simpa using mark_bound (C := C) (S := S) s
    (hD.commute hY (by apply Set.disjoint_left.mpr; simp; omega)) hy

/-- After cycling the trace, dependence on the right block switches placement. -/
def joint (P G W : Op L) := P * G * Pᵀ * W

theorem pair_joint (C D P T F : Op L) (hc : Commute Cᵀ F) :
    pair C D (joint P (Tᵀ*T) F) =
    pair (T * (D*P)ᵀ) (T * (C*P)ᵀ) F := by
  unfold pair joint
  rw [transpose_mul, transpose_transpose]
  rw [show Cᵀ*D*(P*(Tᵀ*T)*Pᵀ*F) = Cᵀ * ((D*P*Tᵀ*T)*(Pᵀ*F)) by simp only [mul_assoc],
    trace_mul_comm Cᵀ]
  rw [show (D*P*Tᵀ*T*(Pᵀ*F))*Cᵀ = D*P*Tᵀ*T*(Pᵀ*F*Cᵀ) by simp only [mul_assoc]]
  have e : Pᵀ*F*Cᵀ = (C*P)ᵀ * F := by
    rw [mul_assoc, ← hc.eq, transpose_mul, mul_assoc]
  rw [e]
  simp only [mul_assoc]

theorem pair_joint_add (C D P G H F : Op L) :
    pair C D (joint P (G+H) F) = pair C D (joint P G F) + pair C D (joint P H F) := by
  simp only [joint, mul_add, add_mul, pair_add]

theorem pair_joint_const (C D P F : Op L) (r : ℝ) :
    pair C D (joint P (r • 1) F) = r * pair C D (gram P * F) := by
  simp only [joint, mul_smul_comm, smul_mul_assoc, mul_one, pair_smul, gram]

theorem across (C D P G B E : Op L) (h₁ : Commute (Cᵀ*D*P) B) (h₂ : Commute E Pᵀ) :
    pair C D ((P*B) * G * (E*Pᵀ)) = pair C D (joint P G (E*B)) := by
  unfold pair joint
  rw [show Cᵀ*D*(P*B*G*(E*Pᵀ)) = (Cᵀ*D*P*B) * (G*(E*Pᵀ)) by simp only [mul_assoc],
    h₁.eq, h₂.eq, mul_assoc B, trace_mul_comm B]
  simp only [mul_assoc]

/-- A proxy for the restored measurement after replacing the relative
Gibbs factor by a local one. G is the Gram matrix of this factor. -/
def proxy (s : Bool) (S G Y : Op L) :=
  if s then S * G * Y * Sᵀ else Y * S * G * Sᵀ

@[simp] theorem proxy_one (s : Bool) (S G : Op L) :
    proxy s S G 1 = S * G * Sᵀ := by simp [proxy]

theorem pair_proxy (s : Bool) (G : Op L)
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q) (he : Qᵀ = Q)
    (hY : Local (Set.Ici k) Y) (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D) :
    pair C D (proxy s (P*Q) G Y) = pair C D (joint P G (mark (!s) Q Y)) := by
  have d : Disjoint (Set.Iio k) (Set.Ici k) := by
    apply Set.disjoint_left.mpr; simp
  have ha := (hC.transpose.mul hD).mul hp
  cases s
  · have ht := across C D P G (Y*Q) Qᵀ (ha.commute (hY.mul hq) d)
      (hq.transpose.commute hp.transpose d.symm)
    have e : Y * (P*Q) = P * (Y*Q) := by
      rw [← mul_assoc, (hY.commute hp d.symm).eq, mul_assoc]
    simpa only [proxy, Bool.false_eq_true, ite_false, transpose_mul, e, Bool.not_false,
      mark, ite_true, he, mul_assoc] using ht
  · have ht := across C D P G Q (Y*Qᵀ) (ha.commute hq d)
      ((hY.mul hq.transpose).commute hp.transpose d.symm)
    simp only [proxy, ite_true, transpose_mul, Bool.not_true, mark, Bool.false_eq_true, ite_false, gram]
    simpa only [he, mul_assoc] using ht

theorem factor_trace {A : Op L} (ha : Local (Set.Iio k) A)
    (hq : Local (Set.Ici k) Q) (hy : Local (Set.Ici k) Y)
    (hs : Qᵀ = Q) (hn : Q ≠ 0) (s : Bool) :
    trace (A * mark s Q Y) =
      trace (Y * gram Q) / trace (gram Q) * trace (A * gram Q) := by
  have d : Disjoint (Set.Iio k) (Set.Ici k) := by
    apply Set.disjoint_left.mpr; simp
  have h₁ := ha.trace_mul (mark_local hq hy s) d
  have h₂ := ha.trace_mul (hq.mul hq.transpose) d
  rw [trace_mark_eq s hs] at h₁
  have hc : 0 < (Fintype.card (Config L):ℝ) := by positivity
  have hp := gram_trace_pos hn
  rw [div_mul_eq_mul_div, eq_div_iff hp.ne']
  apply mul_left_cancel₀ hc.ne'
  rw [← mul_assoc, h₁, mul_left_comm _ (trace (Y*gram Q))]
  unfold gram
  rw [h₂]
  ring

theorem pair_factor (s : Bool) (δ : ℝ)
    (hp : Local (Set.Iio k) P) (hq : Local (Set.Ici k) Q) (he : Qᵀ = Q) (hn : Q ≠ 0)
    (hY : Local (Set.Ici k) Y) (hC : Local (Set.Iio k) C) (hD : Local (Set.Iio k) D) :
    pair C D (joint P (δ • 1) (mark s Q Y)) =
      δ * (trace (Y * gram Q) / trace (gram Q)) * pair C D (gram (P*Q)) := by
  have ef := factor_trace (A := Cᵀ * D * gram P) ((hC.transpose.mul hD).mul (hp.mul hp.transpose)) hq hY he hn s
  have d : Disjoint (Set.Iio k) (Set.Ici k) := by
    apply Set.disjoint_left.mpr; simp
  have eg : gram (P*Q) = gram P * gram Q := by
    rw [gram, transpose_mul, mul_assoc, ← mul_assoc Q, (hp.transpose.commute
      (hq.mul hq.transpose) d).symm.eq, ← mul_assoc]
    rfl
  rw [pair_joint_const, eg]
  unfold pair
  rw [← mul_assoc, ← mul_assoc (Cᵀ*D) (gram P), ef]
  ring

end XXZ
