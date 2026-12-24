module

public import XXZ.Seal

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L i j k a b : ℕ} {S T : Set ℕ} {A : Op L}

def toggle (i : ℕ) (t : Config L) : Config L :=
  fun x => if x.val = i then !t x else t x

@[simp] theorem toggle_twice (i : ℕ) (t : Config L) : toggle i (toggle i t) = t := by
  funext x
  simp only [toggle]
  split <;> simp

def pulse (L i : ℕ) : Op L := Matrix.of (fun s t => if s = toggle i t then 1 else 0)

theorem pulse_local (hi : i ∈ S) : Local S (pulse L i) := by
  constructor
  · intro s t hh j hj
    have he : s = toggle i t := by simpa [pulse] using hh
    rw [he,toggle,ite_eq_right (show j.val ≠ i from fun e => hj (e.symm ▸ hi))]
  · intro z _ s t
    have e : toggle i (flipSites z t) = flipSites z (toggle i t) := by
      funext x
      simp only [toggle,flipSites_apply]
      split <;> cases z x <;> cases t x <;> rfl
    simp [pulse,e]

theorem mul_pulse (A : Op L) (i : ℕ) (s t : Config L) :
    (A * pulse L i) s t = A s (toggle i t) := by
  simp [Matrix.mul_apply,pulse]

@[simp] theorem pulse_t (L i : ℕ) : (pulse L i)ᵀ = pulse L i := by
  ext s t
  have he : t = toggle i s ↔ s = toggle i t := by
    constructor <;> intro h <;> rw [h,toggle_twice]
  simp [pulse,he]

@[simp] theorem pulse_sq (L i : ℕ) : pulse L i * pulse L i = 1 := by
  ext s t
  rw [mul_pulse]
  simp [pulse,Matrix.one_apply]

theorem pulse_norm (L i : ℕ) : ‖pulse L i‖ = 1 := by
  apply norm_orthogonal
  simp

theorem vac_eq_of_columns (h : ∀ (s t : Config L), EmptyOn S t → A s t = 0) :
    A * vac L S = 0 := by
  ext s t
  rw [vac,mul_diagonal]
  split <;> simp_all

theorem vac_columns {B : Op L} (h : ∀ (s t : Config L), EmptyOn S t → A s t = B s t) :
    A * vac L S = B * vac L S := by
  rw [← sub_eq_zero,← sub_mul]
  apply vac_eq_of_columns
  intro s t ht
  rw [Matrix.sub_apply,h s t ht,sub_self]

theorem pulse_pair (hi : i ∈ S) (hl : i < L) (j : ℕ) :
    vac L S * (pulse L i * pulse L j) * vac L S =
      if i = j then vac L S else 0 := by
  split
  · subst j
    simp
  rename_i hne
  apply vac_eq_of_columns
  intro s t ht
  rw [vac,diagonal_mul,mul_pulse,pulse,of_apply]
  split_ifs with hs he <;> simp only [mul_zero,mul_one]
  have ho := hs ⟨i,hl⟩ hi
  rw [he] at ho
  simp [toggle,hne,ht ⟨i,hl⟩ hi] at ho

/-- A basis vector in the one-up subspace, as an operator acting on a local vacuum. -/
def atom (L : ℕ) (S : Set ℕ) (i : ℕ) := pulse L i * vac L S

theorem atom_local (hi : i ∈ S) : Local S (atom L S i) := (pulse_local hi).mul vac_local

theorem atom_norm (L : ℕ) (S : Set ℕ) (i : ℕ) : ‖atom L S i‖ ≤ 1 :=
  one_prod (pulse_norm _ _).le vac_norm

theorem atom_product (hi : i ∈ S) (hl : i < L) (j : ℕ) :
    (atom L S i)ᵀ * atom L S j = if i = j then vac L S else 0 := by
  rw [atom,atom,transpose_mul,vac_tpose,pulse_t,← mul_assoc,mul_assoc _ (pulse L i),
    pulse_pair hi hl]

theorem atom_restrict (h : T ⊆ S) : atom L T i * vac L S = atom L S i := by
  rw [atom,mul_assoc,vac_mul h,atom]

theorem spin_vac (hi : i ∈ S) (hl : i < L) :
    spin L i * vac L S = (-1/2:ℝ) • vac L S := by
  rw [← one_mul (vac L S),← smul_mul_assoc,← mul_assoc,mul_one]
  apply vac_columns
  intro s t ht
  by_cases he : s = t
  · subst s
    simp [spin,zval,hl,ht ⟨i,hl⟩ hi]
  simp [spin,he]

theorem spin_atom (hi : i ∈ S) (hl : i < L) :
    spin L i * atom L S i = (1/2:ℝ) • atom L S i := by
  rw [atom,← mul_assoc,← smul_mul_assoc]
  apply vac_columns
  intro s t ht
  rw [mul_pulse,Matrix.smul_apply,smul_eq_mul]
  by_cases he : s = toggle i t
  · subst s
    simp [spin,zval,hl,toggle,ht ⟨i,hl⟩ hi,pulse]
  simp [spin,he,pulse]

end Band

end XXZ
