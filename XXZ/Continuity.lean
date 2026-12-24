module

public import XXZ.Model

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

section Algebra

variable {ι : Type} [Fintype ι]
variable (A B C : Matrix ι ι ℝ)

theorem liouv_add : liouv A (B + C) = liouv A B + liouv A C := by
  unfold liouv
  rw [mul_add, add_mul]
  abel

theorem liouv_sub : liouv A (B - C) = liouv A B - liouv A C := by
  unfold liouv
  rw [mul_sub, sub_mul]
  abel

theorem liouv_smul (c : ℝ) : liouv A (c • B) = c • liouv A B := by
  simp [liouv, mul_smul_comm, smul_mul_assoc, smul_sub]

theorem liouv_sum {α : Type} (s : Finset α) (f : α → Matrix ι ι ℝ) :
    liouv A (∑ i ∈ s, f i) = ∑ i ∈ s, liouv A (f i) := by
  simp only [liouv, Finset.mul_sum, Finset.sum_mul, sum_sub_distrib]

theorem liouv_flip : liouv A B = -liouv B A := by simp [liouv]

end Algebra

variable {L : ℕ} (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ)

@[simp] theorem link_zero : link L J Δ 0 = 0 := by simp [link]
@[simp] theorem link_end : link L J Δ L = 0 := by simp [link]

theorem spin_transpose (x : ℕ) : (spin L x)ᵀ = spin L x := by simp [spin]

theorem density_transpose (x : ℕ) :
    (density L J Δ h u v x)ᵀ = density L J Δ h u v x := by
  simp [density, link_transpose, spin_transpose]

def mag (L : ℕ) := ∑ x ∈ range L, spin L x

theorem mag_diag : mag L = diagonal (fun s => ∑ x ∈ range L, zval s x) := by
  ext s t
  by_cases e : s = t
  · subst t
    simp [mag, spin, Matrix.sum_apply]
  · simp [mag, spin, Matrix.sum_apply, diagonal_apply_ne _ e]

theorem exchange_mag (a b : Fin L) : Commute (exchange a b) (mag L) := by
  rw [mag_diag]
  show _ * _ = _ * _
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [exchange, of_apply]
  split
  next eq =>
    subst t
    simp only [one_mul, mul_one]
    rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
    convert Equiv.sum_comp (Equiv.swap a b)
      (fun i : Fin L => if s i then (1:ℝ)/2 else -1/2) using 1 <;>
      apply sum_congr rfl <;> intro i _ <;> simp [zval]
  next => simp

theorem diagonal_mag (d : Config L → ℝ) : Commute (diagonal d) (mag L) := by
  rw [mag_diag]
  show _ * _ = _ * _
  rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp [mul_comm]

theorem link_mag (k : ℕ) : Commute (link L J Δ k) (mag L) := by
  unfold link
  split
  · exact ((exchange_mag _ _).smul_left _).add_left (diagonal_mag _)
  · exact Commute.zero_left _

theorem H_mag : Commute (H L J Δ h) (mag L) := by
  unfold H
  exact Commute.sum_left _ _ _ (fun i _ =>
    ((diagonal_mag _).smul_left _).add_left (link_mag J Δ i))

theorem sum_density :
    ∑ x ∈ range L, density L J Δ h u v x = u • mag L + v • H L J Δ h := by
  have ht := sum_range_sub (link L J Δ) L
  rw [sum_sub_distrib, link_zero, link_end, sub_zero, sub_eq_zero] at ht
  simp only [density, mag, H, sum_add_distrib, ← smul_sum, ht]
  module

@[simp] theorem current_zero (A : Op L) (q : ℕ → Op L) : current A q 0 = 0 := by
  simp [current, liouv]

@[simp] theorem current_end :
    current (H L J Δ h) (density L J Δ h u v) L = 0 := by
  rw [current, sum_density, liouv_add, liouv_smul, liouv_smul]
  simp [liouv, (H_mag (L := L) J Δ h).eq]

theorem conservation (A : Op L) (q : ℕ → Op L) (x : ℕ) :
    current A q (x+1) - current A q x = liouv A (q x) := by
  simp only [current, sum_range_succ, liouv_add, add_sub_cancel_left]

/-- Cut weight induced by an arbitrary real site profile `age` (in applications,
the distance to the preceding chosen cut); no side conditions on `age` are
needed in the algebraic identity. -/
def mass (age : ℕ → ℝ) (x : ℕ) := age x + 1 - age (x+1)

def trial (q B : ℕ → Op L) (age : ℕ → ℝ) : Op L :=
  ∑ x ∈ range L, (mass age x • B (x+1) - age x • q x)

def remainder (A : Op L) (q B : ℕ → Op L) (age : ℕ → ℝ) : Op L :=
  ∑ x ∈ range L, mass age x • (current A q (x+1) - liouv A (B (x+1)))

/-- Performs discrete integration by parts along the open chain, including both
ends and any incomplete trailing block. -/
theorem redistribute (A : Op L) (q B : ℕ → Op L) (age : ℕ → ℝ)
    (he : current A q L = 0) :
    total A q = liouv A (trial q B age) + remainder A q B age := by
  have tel := sum_range_sub (fun k => age k • current A q k) L
  rw [he, current_zero, smul_zero, smul_zero, sub_zero] at tel
  unfold total trial remainder
  rw [liouv_sum, ← sum_add_distrib]
  conv_rhs => rw [← add_zero (∑ _ ∈ _, _), ← tel, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [liouv_sub, liouv_smul, liouv_smul, ← conservation A q x]
  unfold mass
  module

theorem polarization (A : Op L) (q : ℕ → Op L) (he : current A q L = 0) :
    total A q = -liouv A (∑ x ∈ range L, (x : ℝ) • q x) := by
  simpa [trial, remainder, mass, liouv, sub_eq_add_neg, add_comm] using
    redistribute A q (fun _ => 0) (fun x => x) he

/-- Isolated charge-splitting identity: when the diagonal part commutes with
the isolated block Hamiltonian, only the exterior boundary commutator remains. -/
theorem corrected_cut (A H₀ boundary outer left right Dleft Dright : Op L)
    (hsplit : A = H₀ + boundary + outer)
    (hdiag : liouv H₀ Dleft = 0)
    (hfixed : Dleft + Dright = left + right)
    (hout : liouv outer (left - Dleft) = 0) :
    left - Dleft = -(right - Dright) ∧
    liouv H₀ left - liouv A (left - Dleft) = -liouv boundary (left - Dleft) := by
  constructor
  · rw [neg_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [← hfixed, add_comm Dleft])
  · have ha (X Y Z : Op L) : liouv (X + Y) Z = liouv X Z + liouv Y Z := by
      unfold liouv
      rw [add_mul, mul_add]
      abel
    rw [hsplit, ha, hout, add_zero, ha, liouv_sub H₀, hdiag, sub_zero]
    abel

end XXZ
