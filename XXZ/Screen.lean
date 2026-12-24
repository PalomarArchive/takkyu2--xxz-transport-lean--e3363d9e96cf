module

public import XXZ.Population

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a b p q n m l r : ℕ} {U X V Y : Op L} {S T G : Set ℕ} {κ J Δ : ℝ} {h : ℕ → ℝ}

theorem trim_right {X A : Op L} {c : ℝ} (hx : ‖X‖ ≤ c) (ha : ‖A‖ ≤ 1) :
    ‖X*A‖ ≤ c := (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ha).trans hx)

theorem trim_left {X A : Op L} {c : ℝ} (hx : ‖X‖ ≤ c) (ha : ‖A‖ ≤ 1) :
    ‖A*X‖ ≤ c := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans hx)

theorem local_sandwich (hx : Local S X) :
    vac L S * X * vac L S = (X (down L) (down L)) • vac L S := by
  classical
  ext s t
  rw [vac, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul, diagonal_apply]
  by_cases hst : s = t
  · subst t
    by_cases hs : EmptyOn S s
    · have he := hx.diag_eq s (down L) (fun i hi => hs i hi)
      simp [hs,he]
    simp [hs]
  rw [ite_eq_right hst,mul_zero]
  split_ifs with hs ht
  · have he : X s t = 0 := by
      by_contra hn
      apply hst
      funext i
      by_cases hi : i.val ∈ S
      · exact (hs i hi).trans (ht i hi).symm
      exact hx.off s t hn i hi
    rw [he,mul_zero,zero_mul]
  all_goals simp

theorem vac_restrict (hx : Local S X) (T : Set ℕ) :
    ‖X * vac L S‖ ≤ ‖X * vac L T‖ := by
  have sqn (A : Op L) : ‖A‖^2 = ‖Aᵀ*A‖ := by
    simpa only [sq,conjTranspose_eq_transpose_of_trivial] using
      (l2_opNorm_conjTranspose_mul_self A).symm
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sqn,sqn,transpose_mul,transpose_mul,vac_tpose,vac_tpose,
    ← mul_assoc _ X,← mul_assoc _ X, mul_assoc (vac L S) Xᵀ,mul_assoc (vac L T) Xᵀ,
    local_sandwich (hx.transpose.mul hx),norm_smul,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (abs_nonneg _) vac_norm).trans
  have he := entry_le (vac L T * (Xᵀ*X) * vac L T) (down L) (down L)
  have hv : EmptyOn T (down L) := fun _ _ => rfl
  simpa only [vac,mul_diagonal,diagonal_mul,ite_eq_left hv,one_mul,mul_one] using he

def screened (U : Op L) (T : Set ℕ) : Op L := rotate Uᵀ (vac L T)

structure Wall (J Δ : ℝ) (h : ℕ → ℝ) (a b : ℕ) (κ : ℝ) (U : Op L) : Prop where
  loc : Local (Set.Ico a b) U
  orth : Uᵀ*U = 1
  inv : U*Uᵀ = 1
  fixed : Commute U (vac L (Set.Ico a b))
  diag : pinch (rotate U (segH L J Δ h a b)) = rotate U (segH L J Δ h a b)
  forth : CloseLocal a b κ U
  back : CloseLocal a b κ Uᵀ

theorem wall_of_box {A : Op m} (hl : a+m ≤ L) (hm : 0 < m)
    (hA : BoxRotation κ (boxH J Δ (window m a h)) A) :
    Wall J Δ h a (a+m) κ (embed hl A) := by
  obtain ⟨h₁,h₂,h₃⟩ := hA.locality a L hl
  refine ⟨h₁,?_,?_,?_,?_,h₂,h₃⟩
  · rw [← embed_tpose,← map_mul,hA.orth,map_one]
  · rw [← embed_tpose,← map_mul,hA.inv,map_one]
  · rw [← embed_vac hl]
    exact (mag_vac hA.mag).map (embed hl)
  rw [← embed_boxH hl hm,← embed_rotate]
  exact embed_fixed hl hA.energy

variable (hu : Wall J Δ h a b κ U)
include hu

theorem Wall.small (T : Set ℕ) : ‖screened U T‖ ≤ 1 :=
  (norm_rotate_le (U := Uᵀ) (by rw [transpose_transpose,hu.inv]) _).trans vac_norm

theorem Wall.support (ht : T ⊆ Set.Ico a b) : Local (Set.Ico a b) (screened U T) :=
  hu.loc.transpose.rotate (vac_local.mono ht)

theorem Wall.keeps (ht : T ⊆ Set.Ico a b) :
    screened U T * vac L (Set.Ico a b) = vac L (Set.Ico a b) := by
  have he := congrArg Matrix.transpose hu.fixed.eq
  rw [transpose_mul,transpose_mul,vac_tpose] at he
  rw [screened,rotate,transpose_transpose,mul_assoc _ Uᵀ,← he,
    ← mul_assoc,mul_assoc U, vac_mul ht,hu.fixed.eq,mul_assoc,hu.inv,mul_one]

theorem Wall.commutes (T : Set ℕ) :
    Commute (segH L J Δ h a b) (screened U T) := by
  have he := pinch_commute (rotate U (segH L J Δ h a b)) (vac L T)
  rw [hu.diag, vac,pinch_diagonal] at he
  change _ * _ = _ * _
  conv_lhs => lhs; rw [← rotate_back hu.inv (segH L J Δ h a b)]
  conv_rhs => rhs; rw [← rotate_back hu.inv (segH L J Δ h a b)]
  have ho : Uᵀ*Uᵀᵀ = 1 := by rw [transpose_transpose,hu.orth]
  rw [screened,← rotate_mul ho,← rotate_mul ho, vac,he.eq]

theorem Wall.near (hs : S ⊆ grow a b l r 0) (ht : grow a b l r n ⊆ T) :
    ‖vac L S * screened U T - screened U T‖ ≤ escape κ n := by
  obtain ⟨A,hA,_,he⟩ := hu.forth l r (vac L S) (vac_local.mono hs) n
  have hε : ‖rotate U (vac L S) - A‖ ≤ 1/2 * escape κ n :=
    he.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right
      (escape_pos _ _).le vac_norm) (by norm_num))
  let B := vac L (Set.Ico a b)
  have hb : rotate U (vac L S) * B = B := by
    have hb' : U * B = B * U := hu.fixed.eq
    rw [rotate,mul_assoc _ U,hb',← mul_assoc,mul_assoc Uᵀ]
    have he' : vac L S * B = B := vac_mul (hs.trans Set.inter_subset_left)
    rw [he',mul_assoc,← hb',← mul_assoc,hu.orth,one_mul]
  have h₁ : ‖(A-1)*B‖ ≤ 1/2 * escape κ n := by
    rw [sub_mul,one_mul]
    rw [show A*B-B=(A-rotate U (vac L S))*B by rw [sub_mul,hb]]
    exact trim_right ((norm_sub_rev _ _).le.trans hε) vac_norm
  have h₂ := (vac_restrict ((hA.mono ht).sub local_one) (Set.Ico a b)).trans h₁
  have h₃ := trim_right hε (vac_norm (L := L) (S := T))
  have h₄ := sum_le_pair h₃ h₂
  rw [← add_mul,sub_add_sub_cancel,sub_mul,one_mul,← add_mul,add_halves,one_mul] at h₄
  have h₅ := norm_rotate_le (U := Uᵀ) (by rw [transpose_transpose,hu.inv])
    (rotate U (vac L S) * vac L T - vac L T)
  rw [rotate_sub,rotate_mul (by rw [transpose_transpose,hu.orth]),rotate_back hu.inv] at h₅
  exact h₅.trans h₄

theorem Wall.far (ht : T ⊆ grow a b l r 0) (hv : Local G V)
    (hd : Disjoint G (grow a b l r n)) :
    ‖liouv V (screened U T)‖ ≤ ‖V‖ * escape κ n := by
  obtain ⟨A,hA,_,he⟩ := hu.back l r (vac L T) (vac_local.mono ht) n
  have hh := norm_comm (le_refl ‖V‖) (he.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (escape_pos _ _).le vac_norm) (by norm_num)))
  rw [liouv_sub,hv.liouv_zero hA hd,sub_zero] at hh
  exact hh.trans_eq (by ring)

omit hu in
theorem screened_tpose (U : Op L) (T : Set ℕ) : (screened U T)ᵀ = screened U T := by
  rw [screened,← rotate_tpose,vac_tpose]

omit hu in
theorem vac_split (L : ℕ) (ha : a ≤ m) (hb : m ≤ b) :
    vac L (Set.Ico a b) = vac L (Set.Ico a m) * vac L (Set.Ico m b) := by
  rw [← vac_union,Set.Ico_union_Ico_eq_Ico ha hb]

omit hu in
theorem link_vac (J Δ : ℝ) (hk : 0 < m) (hl : m < L)
    (ha : a ≤ m-1) (hb : m < b) :
    link L J Δ m * vac L (Set.Ico a b) = (Δ/4) • vac L (Set.Ico a b) := by
  let i : Fin L := ⟨m-1,by omega⟩
  let j : Fin L := ⟨m,hl⟩
  ext s t
  rw [vac,mul_diagonal,Matrix.smul_apply,smul_eq_mul,diagonal_apply]
  by_cases he : EmptyOn (Set.Ico a b) t
  · have hi := he i ⟨ha,show m-1 < b by omega⟩
    have hj := he j ⟨show a ≤ m by omega,hb⟩
    have eq := swap_fixed t i j (hi.trans hj.symm)
    rw [← link_transpose,transpose_apply,link,dite_eq_left ⟨hk,hl⟩]
    unfold i j at eq
    unfold i at hi
    unfold j at hj
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,exchange,of_apply,eq,
      diagonal_apply,zval,dite_eq_left hl,dite_eq_left (show m-1 < L by omega),ite_eq_left he]
    by_cases hst : s=t
    · subst s
      simp [hi,hj,he]
      ring
    simp [hst,Ne.symm hst]
  by_cases hst : s=t
  · subst s; simp [he]
  simp [he,hst]

omit hu in
theorem vac_link (J Δ : ℝ) (hk : 0 < m) (hl : m < L)
    (ha : a ≤ m-1) (hb : m < b) :
    vac L (Set.Ico a b) * link L J Δ m = (Δ/4) • vac L (Set.Ico a b) := by
  have he := congrArg Matrix.transpose (link_vac J Δ hk hl ha hb)
  rwa [transpose_mul,vac_tpose,link_transpose,transpose_smul,vac_tpose] at he

end Band

end XXZ
