module

public import XXZ.Pulse

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L i j k a b : ℕ} {S : Set ℕ} {X : Op L} {J Δ : ℝ} {h : ℕ → ℝ}

theorem toggle_swap (i j : Fin L) (t : Config L) (he : t i = t j) :
    toggle i.val t ∘ Equiv.swap i j = toggle j.val t := by
  funext x
  by_cases hx : x = i
  · subst x
    by_cases hi : i = j
    · subst i; simp
    simp [toggle,← Fin.ext_iff,hi,Ne.symm hi,he]
  by_cases hy : x = j
  · simp [hy,toggle,he]
  simp [Equiv.swap_apply_of_ne_of_ne hx hy,toggle,← Fin.ext_iff,hx,hy]

theorem link_atom (J Δ : ℝ) (hk : 0 < k) (hl : k < L)
    (ha : a ≤ k-1) (hb : k < b)
    (hij : i = k-1 ∧ j = k ∨ i = k ∧ j = k-1) :
    link L J Δ k * atom L (Set.Ico a b) i =
      (J/2) • atom L (Set.Ico a b) j - (Δ/4) • atom L (Set.Ico a b) i := by
  rw [atom,atom,← mul_assoc,← smul_mul_assoc,← smul_mul_assoc,← sub_mul]
  apply vac_columns
  intro s t ht
  let x : Fin L := ⟨k-1,by omega⟩
  let y : Fin L := ⟨k,hl⟩
  have hx := ht x ⟨ha,show k-1 < b by omega⟩
  have hy := ht y ⟨by change a ≤ k; omega,hb⟩
  have he : toggle i t ∘ Equiv.swap x y = toggle j t := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact toggle_swap x y t (hx.trans hy.symm)
    rw [Equiv.swap_comm]
    exact toggle_swap y x t (hy.trans hx.symm)
  have he' : s ∘ Equiv.swap x y = toggle i t ↔ s = toggle j t := by
    constructor
    · intro h₁
      rw [← he,← h₁]
      funext k
      simp
    intro h₁
    rw [h₁,← he]
    funext k
    simp
  have hz : (Δ-J)*zval (toggle i t) (k-1)*zval (toggle i t) k - J/4 = -(Δ/4) := by
    unfold x at hx
    unfold y at hy
    rcases hij with ⟨h₁,_⟩|⟨h₁,_⟩ <;> rw [h₁] <;>
      simp [zval,show k-1 < L by omega,hl,toggle,hx,hy,show k - 1 ≠ k by omega,
        show k ≠ k - 1 by omega] <;> ring
  rw [mul_pulse,link,dite_eq_left ⟨hk,hl⟩]
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,exchange,
    of_apply,pulse,diagonal_apply]
  unfold x y at he'
  simp only [he']
  by_cases h₁ : s = toggle i t
  · simp only [h₁,ite_true,hz]
    ring
  simp [h₁]

theorem comm_atom (A : Op L) (i : ℕ) (S : Set ℕ)
    {c : ℝ} (he : A * vac L S = c • vac L S) (hs : Aᵀ = A) :
    liouv A (atom L S i) = A * atom L S i - c • atom L S i := by
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul,hs,vac_tpose,transpose_smul,vac_tpose] at ht
  rw [liouv,atom,mul_assoc (pulse L i) (vac L S),ht,mul_smul_comm]

theorem spin_pulse (hi : i ∈ S) (hl : i < L) :
    liouv (spin L i) (pulse L i) * vac L S = atom L S i := by
  rw [liouv,sub_mul,mul_assoc,mul_assoc,spin_vac hi hl,mul_smul_comm,← atom,spin_atom hi hl]
  module

theorem link_pulse (J Δ : ℝ) (hk : 0 < k) (hl : k < L)
    (ha : a ≤ k-1) (hb : k < b)
    (hij : i = k-1 ∧ j = k ∨ i = k ∧ j = k-1) :
    liouv (link L J Δ k) (pulse L i) * vac L (Set.Ico a b) =
      (J/2) • atom L (Set.Ico a b) j - (Δ/2) • atom L (Set.Ico a b) i := by
  rw [liouv,sub_mul,mul_assoc,mul_assoc,link_vac _ _ hk hl ha hb,
    mul_smul_comm,← atom,link_atom J Δ hk hl ha hb hij]
  module

theorem spin_away (hi : k ≠ i) :
    liouv (spin L k) (pulse L i) = 0 :=
  (spin_local (Set.mem_singleton k)).liouv_zero (pulse_local (Set.mem_singleton i))
    (by simp [hi])

theorem link_away (hi : k-1 ≠ i) (hj : k ≠ i) :
    liouv (link L J Δ k) (pulse L i) = 0 :=
  (link_local (Set.mem_insert (k-1) {k}) (by simp : k ∈ ({k-1,k}:Set ℕ))).liouv_zero
    (pulse_local (Set.mem_singleton i)) (by simp [Ne.symm hi,Ne.symm hj])


end Band

end XXZ
