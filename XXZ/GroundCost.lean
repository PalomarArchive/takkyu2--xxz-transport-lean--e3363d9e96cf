module

public import XXZ.Vacuum

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L k : ℕ} {h : ℕ → ℝ} {J Δ W β : ℝ} {s i : Config L} {U : Op L}

def baseLink (Δ : ℝ) (k : ℕ) : ℝ := if k = 0 then 0 else Δ/4

def baseEnergy (L : ℕ) (Δ : ℝ) (h : ℕ → ℝ) :=
  ∑ k ∈ range L, (h k * (-1/2) + baseLink Δ k)

theorem link_column (J Δ : ℝ) (hk : 0 < k) (hl : k < L) (s i : Config L) (U : Op L) :
    let a : Fin L := ⟨k-1,by omega⟩
    let b : Fin L := ⟨k,hl⟩
    (link L J Δ k * U) s i =
      J/2 * (unlike a b s * U (s ∘ Equiv.swap a b) i) +
      Δ*zval s (k-1)*zval s k * U s i := by
  intro a b
  rw [decompose_link J Δ hk hl,add_mul,smul_mul_assoc,mul_assoc,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,diagonal_mul,diagonal_mul,Matrix.mul_apply]
  simp [exchange,a,b]

theorem H_column (J Δ : ℝ) (h : ℕ → ℝ) (s i : Config L) (U : Op L) :
    (H L J Δ h * U) s i =
      ∑ k ∈ range L, (h k * (zval s k * U s i) + (link L J Δ k * U) s i) := by
  simp only [H,Finset.sum_mul,Matrix.sum_apply,add_mul,smul_mul_assoc,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,spin,diagonal_mul]

theorem spectral_column (J Δ : ℝ) (h : ℕ → ℝ) (s i : Config L) :
    (H L J Δ h * basis L J Δ h) s i = basis L J Δ h s i * energies L J Δ h i := by
  rw [spectral,Matrix.mul_assoc,basis_left,mul_one,mul_diagonal]

theorem vac_column (J Δ : ℝ) (h : ℕ → ℝ) (i : Config L) (U : Op L) :
    (H L J Δ h * U) (down L) i = baseEnergy L Δ h * U (down L) i := by
  rw [H_column,baseEnergy,Finset.sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mem_range] at hk
  rcases k.eq_zero_or_pos with he|he
  · subst k
    simp [link_zero,baseLink,zval,hk,down,mul_assoc]
  rw [link_column _ _ he hk]
  simp [baseLink,he.ne',zval,hk,show k-1 < L by omega,down,unlike]
  ring

theorem peak_link (J Δ : ℝ) (hl : k < L) (hp : ∀ t, |U t i| ≤ |U s i|) :
    (baseLink Δ k - 2*coupling J Δ * (occupied s (k-1)+occupied s k))*U s i^2 ≤
      U s i * (link L J Δ k * U) s i := by
  have hg := coupling_nonneg J Δ
  rcases k.eq_zero_or_pos with he|he
  · subst k
    rw [link_zero,zero_mul,Matrix.zero_apply,mul_zero,baseLink,ite_eq_left rfl]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (mul_nonneg (by positivity)
      (add_nonneg (occ_range _ _).1 (occ_range _ _).1))) (sq_nonneg _)
  let a : Fin L := ⟨k-1,by omega⟩
  let b : Fin L := ⟨k,hl⟩
  have hb : |U s i * J * U (s ∘ Equiv.swap a b) i| ≤ |J| * U s i^2 := by
    rw [abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hp _) (by positivity)).trans_eq
      (by rw [mul_right_comm,← sq,sq_abs,mul_comm])
  have hn := mul_le_mul_of_nonneg_right (le_abs_self Δ) (sq_nonneg (U s i))
  have hJ := mul_nonneg (abs_nonneg J) (sq_nonneg (U s i))
  have hΔ := mul_nonneg (abs_nonneg Δ) (sq_nonneg (U s i))
  rw [link_column _ _ he hl,baseLink,ite_eq_right he.ne']
  simp only [occupied,zval,dite_eq_left hl,dite_eq_left (show k-1<L by omega),unlike,coupling]
  unfold a b at hb
  cases s ⟨k-1,by omega⟩ <;> cases s ⟨k,hl⟩ <;> norm_num <;>
    linarith only [hJ,hΔ,hn,(abs_le.mp hb).1]

theorem peak_field {l r : ℕ} (hw : 0 ≤ W) (hg : 4*coupling J Δ ≤ W)
    (hh : ∀ j < L, -W ≤ h j)
    (hf : ∀ j < L, j ≠ l → j ≠ r → 4*coupling J Δ ≤ h j) (s : Config L) :
    baseEnergy L Δ h - 6*W ≤
      ∑ k ∈ range L, (h k*zval s k + baseLink Δ k -
        2*coupling J Δ * (occupied s (k-1)+occupied s k)) := by
  have ht : (∑ k ∈ range L, occupied s (k-1)) ≤ (∑ k ∈ range L, occupied s k) + 1 := by
    cases L with
    | zero => simp
    | succ n =>
      rw [sum_range_succ' (fun k => occupied s (k-1)), sum_range_succ]
      simp only [Nat.add_sub_cancel,Nat.zero_sub]
      linarith [(occ_range s 0).2,(occ_range s n).1]
  let fee (j k : ℕ) : ℝ := if k = j then 2*W else 0
  have hf' (j : ℕ) : (∑ k ∈ range L, fee j k) ≤ 2*W := by
    rw [show (∑ k ∈ range L, fee j k) = _ from sum_ite_eq' (range L) j (fun _ => 2*W)]
    split <;> simp [hw]
  have hs : (∑ k ∈ range L, (4*coupling J Δ-h k) * occupied s k) ≤ 4*W := by
    apply le_trans (b := ∑ k ∈ range L, (fee l k + fee r k))
    · apply sum_le_sum
      intro k hk
      rw [mem_range] at hk
      have hb : (4*coupling J Δ-h k) * occupied s k ≤ 2*W :=
        (mul_le_mul_of_nonneg_right (show 4*coupling J Δ-h k ≤ 2*W by linarith [hh _ hk])
          (occ_range s k).1).trans (mul_le_of_le_one_right (by positivity) (occ_range _ _).2)
      unfold fee
      split_ifs with h₁ h₂ <;> try linarith
      rw [zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hf _ hk (by assumption) (by assumption))) (occ_range _ _).1
    rw [sum_add_distrib]
    linarith [hf' l,hf' r]
  simp only [baseEnergy,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left ht (coupling_nonneg J Δ)
  have h₂ : (∑ k ∈ range L, (4*coupling J Δ-h k) * occupied s k) =
      4*coupling J Δ*(∑ k ∈ range L, occupied s k) - (∑ k ∈ range L, h k*zval s k) +
        (∑ k ∈ range L, h k * (-1/2)) := by
    rw [Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold occupied; ring
  linarith only [h₁,h₂,hs,hg,hw]

/-- Lower-bounds every eigenvalue across all magnetization sectors: at a
configuration of maximal eigenvector amplitude, each hopping term acts only on
an unlike bond. -/
theorem energy_floor {l r : ℕ} (hw : 0 ≤ W) (hg : 4*coupling J Δ ≤ W)
    (hh : ∀ j < L, -W ≤ h j)
    (hf : ∀ j < L, j ≠ l → j ≠ r → 4*coupling J Δ ≤ h j) (i : Config L) :
    baseEnergy L Δ h - 6*W ≤ energies L J Δ h i := by
  let U := basis L J Δ h
  obtain ⟨s,_,hp⟩ := exists_max_image univ (fun t => |U t i|) univ_nonempty
  have hn : U s i ≠ 0 := by
    intro he
    have hz (t) : U t i = 0 := by
      have hu := hp t (mem_univ t)
      rw [he,abs_zero] at hu
      exact abs_nonpos_iff.mp hu
    have ht : (Uᵀ * U) i i = 1 := by rw [show Uᵀ * U = 1 from basis_left _ _ _,one_apply_eq]
    simp [Matrix.mul_apply,hz] at ht
  apply (peak_field hw hg hh hf s).trans
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hn)
  have he : (energies L J Δ h i) * U s i ^ 2 = U s i * (H L J Δ h * U) s i := by
    unfold U
    rw [spectral_column]
    ring
  rw [he,H_column,Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro k hk
  linarith only [peak_link J Δ (mem_range.mp hk) (U := U) (s := s) (i := i)
    (fun t => hp t (mem_univ t))]

theorem cold_row (J Δ : ℝ) (h : ℕ → ℝ) (i : Config L) :
    basis L J Δ h (down L) i = 0 ∨ energies L J Δ h i = baseEnergy L Δ h := by
  have he := spectral_column J Δ h (down L) i
  rw [vac_column,mul_comm (baseEnergy _ _ _)] at he
  exact or_iff_not_imp_left.mpr fun hn => (mul_left_cancel₀ hn he).symm

theorem vacuum_mass {l r : ℕ} (hw : 0 ≤ W) (hg : 4*coupling J Δ ≤ W)
    (hh : ∀ j < L, -W ≤ h j)
    (hf : ∀ j < L, j ≠ l → j ≠ r → 4*coupling J Δ ≤ h j) (hβ : 0 ≤ β) :
    exp (-β*(6*W)) / 2^L ≤ avg J Δ h β (vac L (Set.Ico 0 L)) := by
  let U := basis L J Δ h
  let E := energies L J Δ h
  have hn : ∑ i, U (down L) i ^ 2 = 1 := by
    have he := congrArg (fun A : Op L => A (down L) (down L)) (basis_right (L := L) J Δ h)
    simpa [U,Matrix.mul_apply,sq] using he
  have hc : (Fintype.card (Config L) : ℝ) = 2^L := by
    simp [Config]
  have bound (i : Config L) : exp (-β*(6*W)) * exp (-β*E i) ≤ exp (-β*baseEnergy L Δ h) := by
    rw [← exp_add,exp_le_exp]
    have he := mul_le_mul_of_nonneg_left (energy_floor hw hg hh hf i) hβ
    unfold E
    linarith
  have hb : exp (-β*(6*W)) * (∑ i, exp (-β*E i)) ≤ 2^L * exp (-β*baseEnergy L Δ h) := by
    rw [Finset.mul_sum]
    apply (sum_le_sum fun i _ => bound i).trans_eq
    rw [sum_const,card_univ,nsmul_eq_mul,hc]
  have hc' := (div_le_div_iff₀ (by positivity : 0 < (2:ℝ)^L) (partition_pos E β)).mpr
    (hb.trans_eq (mul_comm _ _))
  apply hc'.trans_eq
  rw [full_vac,avg,mean]
  calc
    _ = ∑ i, exp (-β*baseEnergy L Δ h) / (∑ i, exp (-β*E i)) * U (down L) i ^ 2 := by
      rw [← Finset.mul_sum,hn,mul_one]
    _ = _ := by
      apply sum_congr rfl
      intro i _
      have he : rotate U (diagonal (fun s => if s = down L then 1 else 0)) i i =
          U (down L) i ^ 2 := by
        rw [rotate,Matrix.mul_apply]
        simp [mul_diagonal,sq]
      change _ = gibbs E β i * rotate U _ i i
      rw [he,gibbs]
      rcases cold_row J Δ h i with hz|hz
      · simp [U,hz]
      simp [E,hz]

end Band

end XXZ
