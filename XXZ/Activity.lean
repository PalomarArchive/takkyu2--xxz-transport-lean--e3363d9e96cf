module

public import XXZ.Packet

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L p q a b i k : ℕ} {J Δ W : ℝ} {h : ℕ → ℝ}

theorem only_two {G : Type} [AddCommMonoid G] (s : Finset ℕ) (A : ℕ → G)
    (hi : i ∈ s) (hj : i+1 ∈ s) (hzero : ∀ k ∈ s, k ≠ i → k ≠ i+1 → A k = 0) :
    ∑ k ∈ s, A k = A i + A (i+1) := by
  rw [← add_sum_erase s A hi,sum_eq_single_of_mem (i+1) (mem_erase.mpr ⟨by omega,hj⟩)]
  exact fun k hk => hzero k (mem_erase.mp hk).2 (mem_erase.mp hk).1

theorem H_pulse (J Δ : ℝ) (h : ℕ → ℝ) (hp : 0 < p) (hi : i ∈ Ico p q) (hl : q < L) :
    liouv (H L J Δ h) (pulse L i) * vac L (collar p q) =
      (h i - Δ) • atom L (collar p q) i +
        (J/2) • (atom L (collar p q) (i-1) + atom L (collar p q) (i+1)) := by
  rw [mem_Ico] at hi
  rw [H,sum_liouv,only_two _ _ (mem_range.mpr (show i < L by omega))
    (mem_range.mpr (by omega))]
  · have hl₁ := link_pulse (i := i) (j := i-1) J Δ (show 0 < i by omega) (show i < L by omega)
      (show p-1 ≤ i-1 by omega) (show i < q+1 by omega) (.inr ⟨rfl,rfl⟩)
    have hl₂ := link_pulse (i := i) (j := i+1) J Δ (show 0 < i+1 by omega)
      (show i+1 < L by omega) (show p-1 ≤ i+1-1 by omega)
      (show i+1 < q+1 by omega) (.inl ⟨by omega,rfl⟩)
    have hs := spin_pulse (strip_in hi) (by omega : i < L)
    unfold collar at hs
    simp only [add_liouv,smul_liouv,spin_away (show i+1 ≠ i by omega),smul_zero,
      zero_add,add_mul,smul_mul_assoc,hs,
      collar,hl₁,hl₂]
    module
  intro k _ h₁ h₂
  rw [add_liouv,smul_liouv,spin_away h₁,link_away (by omega) h₁,smul_zero,add_zero]

def posWeight (c : ℝ) (i : ℕ) := c - i

def panel (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v c : ℝ) (a b : ℕ) :=
  ∑ k ∈ Ico a b, posWeight c k • density L J Δ h u v k

theorem spin_preserves :
    Preserves (Set.Ico p q) (collar p q) (spin L k) :=
  Preserves.far strip_in (by
    change _ * _ = _ * _
    rw [vac,spin,diagonal_mul_diagonal,diagonal_mul_diagonal]
    simp [mul_comm])

theorem link_preserves (hl : q < L) :
    Preserves (Set.Ico p q) (collar p q) (link L J Δ k) := by
  by_cases he : 0 < k ∧ p ≤ k ∧ k ≤ q
  · exact Preserves.inside strip_in (link_vac J Δ he.1 (by omega)
      (show p-1 ≤ k-1 by omega) (show k < q+1 by omega))
  by_cases hk : k = 0
  · simp [Preserves,hk,link_zero]
  have hk' : Local (Set.Icc (k-1) k) (link L J Δ k) :=
    link_local ⟨le_rfl,by omega⟩ ⟨by omega,le_rfl⟩
  exact Preserves.far strip_in (vac_local.commute hk'
    (by apply Set.disjoint_left.mpr; simp only [Set.mem_Ico,Set.mem_Icc]; omega))

theorem panel_preserves (J Δ : ℝ) (h : ℕ → ℝ) (u v c : ℝ) (a b : ℕ) (hl : q < L) :
    Preserves (Set.Ico p q) (collar p q) (panel L J Δ h u v c a b) := by
  apply Preserves.sum
  intro i _
  exact ((spin_preserves.smul u).add (((spin_preserves.smul (h i)).add
    (((link_preserves hl).add (link_preserves hl)).smul _)).smul v)).smul _

theorem panel_pulse (J Δ : ℝ) (h : ℕ → ℝ) (u v c : ℝ)
    (ha : a < p) (hb : q < b) (hi : i ∈ Ico p q) (hl : q < L) :
    liouv (panel L J Δ h u v c a b) (pulse L i) * vac L (collar p q) =
      (posWeight c i*(u+v*(h i-Δ))) • atom L (collar p q) i +
      (v*J/4*(posWeight c i+posWeight c (i-1))) • atom L (collar p q) (i-1) +
      (v*J/4*(posWeight c i+posWeight c (i+1))) • atom L (collar p q) (i+1) := by
  rw [mem_Ico] at hi
  have hm : i-1 ∈ Ico a b := mem_Ico.mpr (by omega)
  have ht : i ∈ (Ico a b).erase (i-1) := by simp; omega
  have hn : i+1 ∈ (Ico a b).erase (i-1) := by simp; omega
  rw [panel,sum_liouv,← add_sum_erase _ _ hm,only_two _ _ ht hn]
  · have hl₁ := link_pulse (i := i) (j := i-1) J Δ (show 0 < i by omega) (show i < L by omega)
      (show p-1 ≤ i-1 by omega) (show i < q+1 by omega) (.inr ⟨rfl,rfl⟩)
    have hl₂ := link_pulse (i := i) (j := i+1) J Δ (show 0 < i+1 by omega)
      (show i+1 < L by omega) (show p-1 ≤ i+1-1 by omega)
      (show i+1 < q+1 by omega) (.inl ⟨by omega,rfl⟩)
    have hs := spin_pulse (strip_in hi) (by omega : i < L)
    unfold collar at hs ⊢
    simp only [density,smul_liouv,add_liouv,add_mul,smul_mul_assoc,
      show i - 1 + 1 = i by omega,spin_away (show i-1 ≠ i by omega),
      spin_away (show i+1 ≠ i by omega),link_away (show i-1-1 ≠ i by omega)
        (show i-1 ≠ i by omega),link_away (show i+1+1-1 ≠ i by omega)
        (show i+1+1 ≠ i by omega),zero_mul,smul_zero,hl₁,hl₂,hs]
    have e : posWeight c (i-1) = posWeight c i + 1 := by
      rw [posWeight,posWeight,Nat.cast_sub (by omega : 1 ≤ i)]; push_cast; ring
    have e' : posWeight c (i+1) = posWeight c i - 1 := by simp [posWeight]; ring
    rw [e,e']
    module
  intro k hk h₁ h₂
  have hm' := (mem_erase.mp hk).1
  simp only [density,smul_liouv,add_liouv,spin_away h₁,link_away (by omega : k-1 ≠ i) h₁,
    link_away (by omega : k+1-1 ≠ i) (by omega : k+1 ≠ i),smul_zero,add_zero]

end Band

end XXZ
