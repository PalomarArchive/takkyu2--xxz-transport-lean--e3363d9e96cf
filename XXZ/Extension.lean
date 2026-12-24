module

public import XXZ.QuasiLocal
public import XXZ.Embedding

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {L m a : ℕ} {M : ℝ} {A B : Op m} {S T : Set ℕ}

theorem from_mat_bound (hm : 0 ≤ M) (ha : Aᵀ * A ≤ M^2 • (1 : Op m)) : ‖A‖ ≤ M := by
  rw [l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hm
  intro x
  have he := (Matrix.le_iff.mp ha).dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,← sq_vec,← sq_vec,
    ← mul_pow] at he
  change ‖(EuclideanSpace.equiv _ ℝ).symm (A *ᵥ x.ofLp)‖ ≤ M*‖x‖
  exact le_of_sq_le_sq (sub_nonneg.mp he) (by positivity)

variable (hb : a+m ≤ L)

theorem embed_psd (h : 0 ≤ A) : 0 ≤ embed hb A := by
  have e : (CFC.sqrt A)ᵀ * CFC.sqrt A = A := by
    rw [psd_tpose (CFC.sqrt_nonneg _),CFC.sqrt_mul_sqrt_self _ h]
  have g := congrArg (embed hb) e
  rw [map_mul,embed_tpose] at g
  exact g ▸ self_psd _

theorem embed_le (h : A ≤ B) : embed hb A ≤ embed hb B := by
  have he := embed_psd hb (sub_nonneg.mpr h)
  rwa [map_sub,sub_nonneg] at he

theorem norm_embed (A : Op m) : ‖embed hb A‖ ≤ ‖A‖ := by
  have he := embed_le hb (mat_bound (le_refl ‖A‖))
  rw [map_mul,embed_tpose,map_smul,map_one] at he
  exact from_mat_bound (norm_nonneg _) he

theorem outside_eq {s t : Config L} (he : outside hb s = outside hb t) (i : Fin L)
    (hi : ¬(a ≤ i.val ∧ i.val < a+m)) : s i = t i := congrFun he ⟨i,hi⟩

theorem outside_flip (s t z : Config L) :
    outside hb (flipSites z s) = outside hb (flipSites z t) ↔
    outside hb s = outside hb t := by
  constructor <;> intro h <;> funext i <;>
    have he := congrFun h i
  · change (z i.val ^^ s i.val) = (z i.val ^^ t i.val) at he
    exact Bool.xor_right_inj.mp he
  change (z i.val ^^ s i.val) = (z i.val ^^ t i.val)
  exact congrArg (fun w => z i.val ^^ w) he

theorem embed_loc (h : Local S A) (ht : ∀ i ∈ S, a+i ∈ T) : Local T (embed hb A) := by
  constructor
  · intro s t he i hi
    rw [embed_apply] at he
    split at he
    · rename_i he'
      by_cases hi' : a ≤ i.val ∧ i.val < a+m
      · let j : Fin m := ⟨i.val-a,by omega⟩
        have hj : site hb j = i := Fin.ext (Nat.add_sub_of_le hi'.1)
        have hn : j.val ∉ S := fun h' => hi (by
          have e := ht _ h'
          rwa [show a+j.val = i.val from congrArg Fin.val hj] at e)
        have e : s (site hb j) = t (site hb j) := h.off _ _ he j hn
        rwa [hj] at e
      exact outside_eq hb he' i hi'
    exact False.elim (he rfl)
  intro z hz s t
  have he := h.flip (inConf hb z) (fun i hi => hz (site hb i) (ht _ hi)) (inConf hb s) (inConf hb t)
  rw [embed_apply,embed_apply]
  simp only [outside_flip]
  split
  · exact he
  rfl

theorem embed_rotate (U A : Op m) :
    embed hb (rotate U A) = rotate (embed hb U) (embed hb A) := by
  rw [rotate,rotate,map_mul,map_mul,embed_tpose]

end XXZ
