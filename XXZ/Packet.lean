module

public import XXZ.Magnon

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L i j k a b p q : ℕ} {J Δ r s : ℝ} {h f g : ℕ → ℝ}
  {S T : Set ℕ} {X Y : Op L}

def convolve (L p q : ℕ) (f : ℕ → ℝ) : Op L :=
  ∑ i ∈ Ico p q, f i • pulse L i

def packet (L p q : ℕ) (S : Set ℕ) (f : ℕ → ℝ) := convolve L p q f * vac L S

def innerSum (p q : ℕ) (f g : ℕ → ℝ) := ∑ i ∈ Ico p q, f i * g i

def OnStrip (p q : ℕ) (f : ℕ → ℝ) : Prop := ∀ i, i ∉ Ico p q → f i = 0

def collar (p q : ℕ) := Set.Ico (p-1) (q+1)

theorem strip_in : Set.Ico p q ⊆ collar p q :=
  Set.Ico_subset_Ico (Nat.sub_le _ _) (by omega)

theorem atom_sum (L p q : ℕ) (T : Set ℕ) (f : ℕ → ℝ) :
    packet L p q T f = ∑ i ∈ Ico p q, f i • atom L T i := by
  simp only [packet,convolve,Finset.sum_mul,smul_mul_assoc,atom]

theorem packet_local (hS : Set.Ico p q ⊆ S) : Local S (packet L p q S f) := by
  rw [atom_sum]
  exact local_sum fun i hi => (atom_local (hS (mem_Ico.mp hi))).smul _

theorem packet_norm (hn : ∑ i ∈ Ico p q, |f i| ≤ 1) :
    ‖packet L p q S f‖ ≤ 1 := by
  rw [atom_sum]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) hn)
  intro i _
  exact (smul_le le_rfl (atom_norm _ _ _)).trans_eq (mul_one _)

theorem pair_atom (hS : Set.Ico p q ⊆ S) (hl : q ≤ L) (hf : OnStrip p q f) (j : ℕ) :
    (packet L p q S f)ᵀ * atom L S j = f j • vac L S := by
  rw [atom_sum,transpose_sum,Finset.sum_mul]
  by_cases hj : j ∈ Ico p q
  · rw [sum_eq_single_of_mem j hj]
    · rw [transpose_smul,smul_mul_assoc,atom_product (hS (mem_Ico.mp hj))
        ((mem_Ico.mp hj).2.trans_le hl),ite_eq_left rfl]
    intro i hi hne
    rw [transpose_smul,smul_mul_assoc,atom_product (hS (mem_Ico.mp hi))
      ((mem_Ico.mp hi).2.trans_le hl),ite_eq_right hne,smul_zero]
  rw [hf j hj,zero_smul]
  apply sum_eq_zero
  intro i hi
  rw [transpose_smul,smul_mul_assoc,atom_product (hS (mem_Ico.mp hi))
    ((mem_Ico.mp hi).2.trans_le hl),ite_eq_right (show i ≠ j by rintro rfl; exact hj hi),smul_zero]

theorem packet_dot (hS : Set.Ico p q ⊆ S) (hl : q ≤ L) (hf : OnStrip p q f) (g : ℕ → ℝ) :
    (packet L p q S f)ᵀ * packet L p q S g = innerSum p q f g • vac L S := by
  rw [atom_sum _ _ _ _ g,Finset.mul_sum,innerSum,Finset.sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm,pair_atom hS hl hf,smul_smul,mul_comm]

theorem packet_restrict (hS : T ⊆ S) :
    packet L p q T f * vac L S = packet L p q S f := by
  rw [packet,packet,mul_assoc,vac_mul hS]

theorem packet_transpose (hS : T ⊆ S) :
    vac L S * (packet L p q T f)ᵀ = (packet L p q S f)ᵀ := by
  rw [← packet_restrict hS,transpose_mul,vac_tpose]

/-- Predicate stating that `Y` maps states with all sites in `T` down into
states with all sites in `S` down. -/
def Preserves (S T : Set ℕ) (Y : Op L) : Prop :=
  vac L S * Y * vac L T = Y * vac L T

theorem Preserves.far (hst : S ⊆ T) (hc : Commute (vac L S) Y) :
    Preserves S T Y := by
  rw [Preserves,hc.eq,mul_assoc,vac_mul hst]

theorem Preserves.inside (hst : S ⊆ T) {c : ℝ} (hc : Y * vac L T = c • vac L T) :
    Preserves S T Y := by
  rw [Preserves,mul_assoc,hc,mul_smul_comm,vac_mul hst]

theorem Preserves.add (hx : Preserves S T X) (hy : Preserves S T Y) : Preserves S T (X+Y) := by
  rw [Preserves,mul_add,add_mul,hx,hy,add_mul]

theorem Preserves.smul (hx : Preserves S T X) (c : ℝ) : Preserves S T (c • X) := by
  rw [Preserves,mul_smul_comm,smul_mul_assoc,hx,smul_mul_assoc]

theorem Preserves.sum (s : Finset ℕ) (F : ℕ → Op L)
    (hf : ∀ i ∈ s, Preserves S T (F i)) : Preserves S T (∑ i ∈ s, F i) := by
  rw [Preserves,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
  exact sum_congr rfl hf

theorem packet_test (hl : q ≤ L) (hf : OnStrip p q f) (ho : innerSum p q f g = 0)
    (hst : Set.Ico p q ⊆ T) (hy : Preserves (Set.Ico p q) T Y) :
    (packet L p q T f)ᵀ * Y * packet L p q T g =
      (packet L p q T f)ᵀ * (liouv Y (convolve L p q g) * vac L T) := by
  have he : (packet L p q T f)ᵀ * packet L p q (Set.Ico p q) g = 0 := by
    rw [← packet_transpose hst,mul_assoc,packet_dot Set.Subset.rfl hl hf,ho,zero_smul,mul_zero]
  have hy' : Y * vac L T = vac L (Set.Ico p q) * (Y * vac L T) :=
    hy.symm.trans (mul_assoc _ _ _)
  rw [liouv,sub_mul,mul_sub,mul_assoc (convolve L p q g),hy',
    ← mul_assoc (convolve L p q g),← packet,← mul_assoc _ (packet L p q (Set.Ico p q) g),
    he,zero_mul,sub_zero,mul_assoc,mul_assoc Y]
  rfl

end Band

end XXZ
