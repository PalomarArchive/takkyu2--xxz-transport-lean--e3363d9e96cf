module

public import XXZ.Response

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L m a b k : ℕ} {S T : Set ℕ} {h : ℕ → ℝ} {J Δ W β : ℝ}

def down (L : ℕ) : Config L := fun _ => false

def EmptyOn (S : Set ℕ) (s : Config L) : Prop :=
  ∀ i : Fin L, i.val ∈ S → s i = false

open Classical in
def vac (L : ℕ) (S : Set ℕ) : Op L :=
  diagonal (fun s => if EmptyOn S s then 1 else 0)

theorem vac_local : Local S (vac L S) := by
  apply local_diag
  intro s t he
  have hh : EmptyOn S s ↔ EmptyOn S t :=
    ⟨fun h i hi => (he i hi).symm.trans (h i hi), fun h i hi => (he i hi).trans (h i hi)⟩
  split_ifs <;> grind

theorem vac_norm : ‖vac L S‖ ≤ 1 := by
  apply diag_le zero_le_one
  intro s
  split <;> norm_num

@[simp] theorem vac_tpose : (vac L S)ᵀ = vac L S := by simp [vac]

theorem vac_mul (h : S ⊆ T) : vac L S * vac L T = vac L T := by
  classical
  rw [vac,vac,diagonal_mul_diagonal]
  congr 1
  funext s
  by_cases he : EmptyOn T s
  · simp [he,show EmptyOn S s from fun i hi => he i (h hi)]
  simp [he]

@[simp] theorem vac_sq : vac L S * vac L S = vac L S := vac_mul Set.Subset.rfl

theorem vac_union (L : ℕ) (S T : Set ℕ) : vac L (S ∪ T) = vac L S * vac L T := by
  rw [vac,vac,vac,diagonal_mul_diagonal]
  congr 1
  funext s
  have e : EmptyOn (S ∪ T) s ↔ EmptyOn S s ∧ EmptyOn T s := by
    simp only [EmptyOn, Set.mem_union]
    grind
  split_ifs <;> grind

theorem empty_full (s : Config L) : EmptyOn (Set.Ico 0 L) s ↔ s = down L :=
  ⟨fun h => funext fun i => h i ⟨Nat.zero_le _,i.isLt⟩,fun e => by rw [e]; intro _ _; rfl⟩

theorem full_vac (m : ℕ) : vac m (Set.Ico 0 m) =
    diagonal (fun s => if s = down m then (1:ℝ) else 0) := by simp [vac,empty_full]

theorem empty_in (hb : a+m ≤ L) (s : Config L) :
    EmptyOn (Set.Ico a (a+m)) s ↔ inConf hb s = down m := by
  constructor
  · intro he
    funext i
    exact he (site hb i) (by simp [site])
  intro he i hi
  have hi' := Set.mem_Ico.mp hi
  let j : Fin m := ⟨i.val-a,by omega⟩
  have eq : site hb j = i := by ext; simp [site,j]; omega
  rw [← eq]
  exact congrFun he j

theorem embed_vac (hb : a+m ≤ L) :
    embed hb (vac m (Set.Ico 0 m)) = vac L (Set.Ico a (a+m)) := by
  rw [full_vac,embed_diag,vac]
  simp only [empty_in hb]

def occupied (s : Config L) (k : ℕ) : ℝ := zval s k + 1/2

theorem occ_range (s : Config L) (k : ℕ) : occupied s k ∈ Set.Icc (0:ℝ) 1 := by
  unfold occupied zval
  split_ifs <;> norm_num

theorem occ_val (s : Config L) (hk : k < L) :
    occupied s k = if s ⟨k,hk⟩ then 1 else 0 := by
  simp only [occupied,zval,dite_eq_left hk]
  split <;> norm_num

theorem occ_down (hk : k < L) : occupied (down L) k = 0 := by simp [occ_val _ hk,down]

theorem occ_sum (s : Config L) :
    (∑ i ∈ range L, occupied s i) = (∑ i ∈ range L, zval s i) + L*(1/2:ℝ) := by
  simp [occupied,sum_add_distrib]

theorem same_zero_charge (s : Config L)
    (he : ∑ i ∈ range L, zval s i = ∑ i ∈ range L, zval (down L) i) :
    s = down L := by
  have hz : ∑ i ∈ range L, occupied s i = 0 := by
    rw [occ_sum,he,← occ_sum]
    exact sum_eq_zero fun i hi => occ_down (mem_range.mp hi)
  funext i
  have ht := (sum_eq_zero_iff_of_nonneg
    (fun i (_ : i ∈ range L) => (occ_range s i).1)).mp hz i.val (mem_range.mpr i.isLt)
  simpa [occ_val _ i.isLt,down] using ht

theorem mag_vac {U : Op L} (hU : Commute U (mag L)) :
    Commute U (vac L (Set.Ico 0 L)) := by
  have hu := hU.eq
  rw [mag_diag] at hu
  change _ * _ = _ * _
  rw [full_vac]
  ext s t
  rw [mul_diagonal,diagonal_mul]
  by_cases hz : U s t = 0
  · simp [hz]
  have hh := congrArg (fun A : Op L => A s t) hu
  simp only [mul_diagonal,diagonal_mul] at hh
  rw [mul_comm (U s t)] at hh
  have he := mul_right_cancel₀ hz hh
  have eq : s = down L ↔ t = down L := by
    constructor
    · intro hs
      rw [hs] at he
      exact same_zero_charge t he
    intro ht
    rw [ht] at he
    exact same_zero_charge s he.symm
  simp [eq,mul_comm]

theorem interval_vac (hb : a+m ≤ L) (hm : 0 < m) :
    Commute (segH L J Δ h a (a+m)) (vac L (Set.Ico a (a+m))) := by
  rw [← embed_boxH hb hm,← embed_vac hb]
  exact (mag_vac (H_mag (L := m) J Δ _)).map (embed hb)

end Band

end XXZ
