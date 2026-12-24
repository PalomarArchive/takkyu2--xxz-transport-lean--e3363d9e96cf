module

public import XXZ.Conjugation

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real Atom

variable {m k : ℕ} {lam r B : ℝ}

theorem norm_collect_le {α E : Type*} [NormedAddCommGroup E] {us : List α}
    {f : α → E} {g : α → ℝ} (h : ∀ u ∈ us, ‖f u‖ ≤ g u) :
    ‖collect us f‖ ≤ collect us g := by
  induction us with
  | nil => simp
  | cons u us ih =>
    exact (norm_add_le _ _).trans (add_le_add (h u List.mem_cons_self)
      (ih (fun v hv => h v (List.mem_cons_of_mem _ hv))))

theorem Atom.weigh_total {us : List (Atom m)} (h : Small lam r B us)
    (hf : ∀ u ∈ us, u.tile.fits m) :
    collect us (weigh lam r) ≤ m*B := by
  have he (u : Atom m) (hu : u ∈ us) : weigh lam r u ≤ ∑ i ∈ range m, point lam r i u := by
    have hx : u.tile.seg.right ∈ range m := mem_range.mpr (hf u hu)
    exact (point_here u.tile.seg.right_mem lam r).symm.trans_le
      (single_le_sum (f := fun i => point lam r i u) (fun _ _ => point_nonneg _ _ _ _) hx)
  apply (collect_le he).trans
  rw [collect_sum]
  exact (sum_le_sum (fun i (_ : i ∈ range m) => h i)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

theorem fee_geometric (hl : 64 ≤ lam) (k : ℕ) : fee lam k ≤ (1/2)^k := by
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_floor_one]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le he k)
  rw [← exp_nat_mul,fee]
  apply exp_le_exp.mpr
  nlinarith [wave_linear k,Nat.cast_nonneg (α := ℝ) k]

theorem Atom.Source.done_fund {O : Oracle m} {t q : ℕ} {u : Atom m}
    (hu : u.Source lam k O t q) : 0 ≤ (u.done k t).fund := by
  change 0 ≤ u.fund - (3*((t:ℝ)-1)+2/5*t)*wave k
  have hw := wave_pos k
  linarith only [hu.credit,Nat.cast_nonneg (α := ℝ) u.tile.seg.width,hw,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) t) hw.le]

namespace Stage

variable (S : Stage m lam k)

theorem residual_bound (a : Fields m) :
    ‖S.residual a‖ ≤ (1/2:ℝ)^k * (m*exp (-lam)) := by
  have h := S.stock.right
  have ht := weigh_total h.small (fun _ hu => (h.valid _ hu).fits)
  have hp (u : Atom m) (hu : u ∈ S.vs) :
      ‖op a u‖ ≤ fee lam k * weigh lam (reserve k) u := by
    have hg := h.valid _ hu
    have he := hg.derivative S.positive (reserve_pos k).le
    rw [S.current _ hu] at he
    refine (hg.norm_le a).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left he (show 0 ≤ fee lam k from (exp_pos _).le))
    rw [← mul_assoc,mul_comm (fee _ _),gain_fee,one_mul]
  apply (norm_collect_le hp).trans
  rw [mul_collect]
  exact mul_le_mul (fee_geometric S.large k) ht
    (collect_nonneg fun _ _ => weigh_nonneg _ _ _) (by positivity)

theorem commTerm_bound (a : Fields m) {n : ℕ} (hn : 1 ≤ n) :
    ‖commTerm (S.skewOp a) (S.residual a) (S.fastOp a) n‖ ≤
      (1/2:ℝ)^n * (m*margin lam k) := by
  have hm := S.homogeneous_mass hn
  have ht := weigh_total hm (fun _ hu => (S.homogeneous_valid hn _ hu).good.fits)
  rw [← S.homogeneous_value]
  apply le_trans _ (ht.trans_eq (by ring : _ = (1/2:ℝ)^n * (m*margin lam k)))
  refine norm_collect_le (fun u hu => ?_)
  apply ((S.homogeneous_valid hn _ hu).good.norm_le a).trans
  apply le_mul_of_one_le_left u.nonneg
  apply one_le_exp_iff.mpr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  have h := (source_iterated S.generator_valid (S.inner_valid n) n _ hv).scaleBy (n.factorial:ℝ)⁻¹
  exact add_nonneg (mul_nonneg S.positive h.done_fund)
    (mul_nonneg (reserve_pos _).le (Nat.cast_nonneg _))

theorem truncation {a : Fields m} (hv : (S.residual a)ᵀ = S.residual a)
    (N : ℕ) (h : Passes (S.step N).oracle lam (k+1) a) :
    ‖NormedSpace.exp (S.skewOp a) * S.matrix a * NormedSpace.exp (-S.skewOp a) -
      (S.step N).matrix a‖ ≤ (1/2:ℝ)^N * (m*margin lam k) := by
  rw [S.step_matrix N h]
  have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply ((S.tail_sum hv N).norm_le_of_bounded
    ((hg.mul_right ((1/2:ℝ)^(N+1))).mul_right (m*margin lam k)) ?_).trans
  · rw [pow_succ]
    exact le_of_eq (by ring)
  intro n
  rw [← pow_add,← add_assoc]
  exact S.commTerm_bound a (Nat.succ_pos _)

theorem precise {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ a : Fields m, (S.residual a)ᵀ = S.residual a →
      Passes (S.step N).oracle lam (k+1) a →
      ‖NormedSpace.exp (S.skewOp a) * S.matrix a * NormedSpace.exp (-S.skewOp a) -
        (S.step N).matrix a‖ ≤ ε := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (m*margin lam k)
  rw [zero_mul] at ht
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds he)).exists
  exact ⟨N,fun _ hv h => (S.truncation hv N h).trans hN.le⟩

end Stage

end XXZ
