module

public import XXZ.Tails

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
variable {L m a : ℕ}

abbrev Exterior (L a m : ℕ) := {i : Fin L // ¬ (a ≤ i.val ∧ i.val < a+m)} → Bool

def site (hb : a+m ≤ L) (i : Fin m) : Fin L := ⟨a+i.val,by omega⟩

theorem site_inj (hb : a+m ≤ L) : Function.Injective (site hb) := by
  intro i j h
  simpa [site, Fin.ext_iff] using h

def factor (hb : a+m ≤ L) : Config L ≃ Config m × Exterior L a m where
  toFun s := (s ∘ site hb, fun i => s i.1)
  invFun p i :=
    if h : a ≤ i.val ∧ i.val < a+m then p.1 ⟨i.val-a,by omega⟩ else p.2 ⟨i,h⟩
  left_inv s := by
    funext i
    simp only [Function.comp_apply]
    split
    · congr 1
      apply Fin.ext
      simp only [site]
      omega
    rfl
  right_inv p := by
    apply Prod.ext
    · funext i
      simp [site, i.isLt]
    · funext i
      simp [i.property]

abbrev inConf (hb : a+m ≤ L) (s : Config L) := (factor hb s).1
abbrev outside (hb : a+m ≤ L) (s : Config L) := (factor hb s).2

theorem factor_ext (hb : a+m ≤ L) {s r : Config L} :
    s = r ↔ inConf hb s = inConf hb r ∧ outside hb s = outside hb r := by
  rw [← (factor hb).injective.eq_iff,Prod.ext_iff]

def inserted (hb : a+m ≤ L) (A : Op m) : Op L :=
  Matrix.of fun s r => if outside hb s = outside hb r then A (inConf hb s) (inConf hb r) else 0

theorem inserted_diag (hb : a+m ≤ L) (f : Config m → ℝ) :
    inserted hb (diagonal f) = diagonal (fun s => f (inConf hb s)) := by
  ext s r
  simp only [inserted,of_apply,diagonal_apply,factor_ext hb]
  split_ifs <;> first | rfl | tauto

theorem inserted_one (hb : a+m ≤ L) : inserted hb 1 = 1 := by
  simpa only [diagonal_one] using inserted_diag hb (fun _ => 1)

theorem inserted_mul (hb : a+m ≤ L) (A B : Op m) :
    inserted hb (A*B) = inserted hb A * inserted hb B := by
  ext s r
  rw [Matrix.mul_apply, ← Equiv.sum_comp (factor hb).symm, Fintype.sum_prod_type]
  simp only [inserted,of_apply,inConf,outside,Equiv.apply_symm_apply,Matrix.mul_apply,
    ite_mul,zero_mul,mul_ite,mul_zero]
  split <;> simp_all

/-- Extends an operator on `Fin m` to the ambient chain of length `L` by
acting as the identity outside `[a, a + m)`. -/
def embed (hb : a+m ≤ L) : Op m →ₐ[ℝ] Op L where
  toFun := inserted hb
  map_one' := inserted_one hb
  map_zero' := by ext; simp [inserted]
  map_add' := by
    intro A B
    ext s r
    simp only [inserted,of_apply,Matrix.add_apply]
    split <;> simp_all
  map_mul' := inserted_mul hb
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one,Algebra.algebraMap_eq_smul_one]
    conv_rhs => rw [← inserted_one hb]
    ext s r
    simp only [inserted,of_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> simp

variable (hb : a+m ≤ L)

theorem embed_apply (A : Op m) (s r : Config L) :
    embed hb A s r = if outside hb s = outside hb r then A (inConf hb s) (inConf hb r) else 0 :=
  rfl

theorem embed_diag (f : Config m → ℝ) :
    embed hb (diagonal f) = diagonal (fun s => f (inConf hb s)) := inserted_diag hb f

theorem embed_tpose (A : Op m) : embed hb Aᵀ = (embed hb A)ᵀ := by
  ext s r
  simp only [embed_apply,transpose_apply]
  simp only [@eq_comm _ (outside hb s) (outside hb r)]

theorem embed_trace (A : Op m) :
    trace (embed hb A) = trace A * Fintype.card (Exterior L a m) := by
  rw [trace, ← Equiv.sum_comp (factor hb).symm, Fintype.sum_prod_type]
  simp only [diag_apply,embed_apply,ite_true,inConf,Equiv.apply_symm_apply,
    sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum]
  rw [mul_comm]
  rfl

theorem embed_heat (A : Op m) (t : ℝ) : embed hb (heat A t) = heat (embed hb A) t := by
  let f := (embed hb).toLinearMap.toContinuousLinearMap
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • A)).mapL f
  have h' := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • embed hb A)
  apply HasSum.unique _ h'
  convert h using 1
  funext n
  change _ = embed hb _
  simp only [NormedSpace.expSeries_apply_eq,map_smul,map_pow]
  rfl

theorem embed_evolve (A B : Op m) (t : ℝ) :
    embed hb (evolve A B t) = evolve (embed hb A) (embed hb B) t := by
  simp only [evolve,map_mul,embed_heat,map_neg]

theorem embed_expected (S A : Op m) :
    expected (embed hb S) (embed hb A) = expected S A := by
  have hp : (Fintype.card (Exterior L a m) : ℝ) ≠ 0 := by positivity
  simp only [expected, gram, ← embed_tpose, ← map_mul, embed_trace]
  exact mul_div_mul_right _ _ hp

theorem embed_sample (A B : Op m) :
    embed hb (samplePair A B) = samplePair (embed hb A) (embed hb B) := by
  simp only [samplePair,map_smul,map_add,map_mul,embed_tpose]

theorem zval_in {x : ℕ} (hx : x < m) (s : Config L) :
    zval (inConf hb s) x = zval s (a+x) := by
  rw [zval,dite_eq_left hx,zval,dite_eq_left (show a+x < L by omega)]
  rfl

theorem embed_spin {x : ℕ} (hx : x < m) : embed hb (spin m x) = spin L (a+x) := by
  simp only [spin,embed_diag,zval_in hb hx]

theorem site_swap (i j k : Fin m) :
    Equiv.swap (site hb i) (site hb j) (site hb k) = site hb (Equiv.swap i j k) := by
  simp only [Equiv.swap_apply_def,(site_inj hb).eq_iff]
  split_ifs <;> rfl

theorem embed_exchange (i j : Fin m) :
    embed hb (exchange i j) = exchange (site hb i) (site hb j) := by
  ext s r
  let τ := Equiv.swap (site hb i) (site hb j)
  have hin : inConf hb (s ∘ τ) = (inConf hb s) ∘ Equiv.swap i j := by
    funext k
    exact congrArg s (site_swap hb i j k)
  have hout : outside hb (s ∘ τ) = outside hb s := by
    funext k
    have he (l : Fin m) : k.val ≠ site hb l := by
      intro e
      apply k.property
      rw [e]
      simp [site,l.isLt]
    exact congrArg s (Equiv.swap_apply_of_ne_of_ne (he i) (he j))
  have he : s ∘ τ = r ↔ (inConf hb s) ∘ Equiv.swap i j = inConf hb r ∧
      outside hb s = outside hb r := by rw [factor_ext hb,hin,hout]
  simp only [embed_apply, exchange, of_apply, show Equiv.swap (site hb i) (site hb j) = τ from rfl, he]
  split_ifs <;> first | rfl | tauto

variable (J Δ : ℝ)

theorem embed_link {k : ℕ} (hk : 0 < k) (hm : k < m) :
    embed hb (link m J Δ k) = link L J Δ (a+k) := by
  rw [link,dite_eq_left ⟨hk,hm⟩,link,dite_eq_left (show 0<a+k ∧ a+k<L by omega),
    map_add,map_smul,embed_exchange,embed_diag]
  have e : a+k-1 = a+(k-1) := by omega
  simp only [zval_in hb hm,zval_in hb (show k-1 < m by omega)]
  congr 1
  · congr 2
    apply Fin.ext
    exact e.symm
  · simp only [e]

theorem embed_comm (A B : Op m) :
    embed hb (liouv A B) = liouv (embed hb A) (embed hb B) := by
  simp only [liouv,map_sub,map_mul]

variable {g h : ℕ → ℝ}

theorem embed_cell (hh : ∀ x < m, g x = h (a+x)) {k : ℕ} (hk : 0 < k) (hm : k < m) :
    embed hb (cell m J Δ g k) = cell L J Δ h (a+k) := by
  rw [cell,map_add,map_smul,embed_link hb J Δ hk hm,embed_spin hb hm,hh k hm,cell]

theorem embed_seg (hh : ∀ x < m, g x = h (a+x)) {x y : ℕ} (hx : x < y) (hy : y ≤ m) :
    embed hb (segH m J Δ g x y) = segH L J Δ h (a+x) (a+y) := by
  rw [segH_first J Δ g hx,segH_first J Δ h (by omega : a+x < a+y),
    map_add,map_smul,embed_spin hb (hx.trans_le hy),hh x (hx.trans_le hy),map_sum]
  congr 1
  rw [show a+x+1 = x+1+a by omega, show a+y = y+a by omega,← sum_Ico_add]
  exact sum_congr rfl fun i hi => embed_cell hb J Δ hh
    (by have := mem_Ico.mp hi; omega) ((mem_Ico.mp hi).2.trans_le hy)

theorem embed_cut (hh : ∀ x < m, g x = h (a+x)) {k : ℕ} (hk : 2 ≤ k) (hm : k+2 ≤ m)
    (u v : ℝ) : embed hb (cutCurrent m J Δ g u v k) = cutCurrent L J Δ h u v (a+k) := by
  have hk' : k < m := by omega
  have hk₀ : 0 < k := by omega
  have he : k-1 < m := by omega
  simp only [cutCurrent,map_add,map_smul,embed_comm,embed_link hb J Δ hk₀ hk',
    embed_spin hb hk',embed_spin hb he,hh k hk',embed_cell hb J Δ hh (by omega : 0 < k-1) he,
    embed_link hb J Δ (Nat.succ_pos k) (by omega : k+1 < m),
    show a+k-1 = a+(k-1) by omega, Nat.add_assoc a k 1]

theorem embed_core (hh : ∀ x < m, g x = h (a+x)) {k n : ℕ} (hk : n+3 ≤ k) (hm : k+n+3 ≤ m) :
    embed hb (core m J Δ g k n) = core L J Δ h (a+k) n := by
  unfold core glued lo hi
  rw [embed_seg hb J Δ hh (by omega) (by omega)]
  congr 1 <;> omega

theorem embed_state (hh : ∀ x < m, g x = h (a+x)) (hm : 0 < m) (β : ℝ) (A : Op m) :
    state L J Δ h β a (a+m) (embed hb A) = state m J Δ g β 0 m A := by
  have he : embed hb (halfGibbs m J Δ g β 0 m) = halfGibbs L J Δ h β a (a+m) := by
    rw [halfGibbs,embed_heat,map_neg,embed_seg hb J Δ hh hm le_rfl,add_zero,halfGibbs]
  rw [state,← he,embed_expected,state]

theorem embed_trimmed (hh : ∀ x < m, g x = h (a+x)) {k l n : ℕ}
    (hk : n+3 ≤ k) (hm : k+n+3 ≤ m) (hl : 2 ≤ l) (hl' : l+2 ≤ m) (u v t : ℝ) :
    embed hb (trimmed J Δ g u v t m k l n) = trimmed J Δ h u v t L (a+k) (a+l) n := by
  rw [trimmed,embed_sample,embed_evolve,embed_core hb J Δ hh hk hm,
    embed_cut hb J Δ hh (by omega : 2 ≤ k) (by omega),embed_cut hb J Δ hh hl hl',trimmed]

end XXZ
