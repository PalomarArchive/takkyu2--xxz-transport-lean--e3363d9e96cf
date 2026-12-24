module

public import XXZ.Model

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real ProbabilityTheory
open scoped NNReal ENNReal

/-- Pointwise convergence of all bilateral Laplace transforms, with integrability
included since the Bochner integral defaults to zero. -/
structure LaplaceLimit (μ : ℕ → Measure ℝ) (f : ℝ → ℝ) : Prop where
  finite : ∀ n, IsFiniteMeasure (μ n)
  int : ∀ n t, Integrable (fun x => Real.exp (t*x)) (μ n)
  lim : ∀ t, Tendsto (fun n => mgf id (μ n) t) atTop (𝓝 (f t))

def capExp (t : ℝ) (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨(fun x => min (exp (t*x)) (k:ℝ)), by fun_prop⟩ k (by
      intro x y
      change dist (min (exp (t*x)) (k:ℝ)) (min (exp (t*y)) (k:ℝ)) ≤ k
      rw [Real.dist_eq, abs_le]
      have hx : 0 ≤ min (exp (t*x)) (k:ℝ) := by positivity
      have hy : 0 ≤ min (exp (t*y)) (k:ℝ) := by positivity
      constructor <;> linarith [min_le_right (exp (t*x)) (k:ℝ),min_le_right (exp (t*y)) (k:ℝ)])

theorem capExp_le (t : ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ capExp t k x ∧ capExp t k x ≤ exp (t*x) :=
  ⟨le_min (exp_pos _).le (Nat.cast_nonneg _),min_le_left _ _⟩

theorem cap_error (t : ℝ) (k : ℕ) (x : ℝ) :
    k * (exp (t*x) - capExp t k x) ≤ exp (2*t*x) := by
  rw [show 2*t*x = t*x + t*x by ring,exp_add]
  change (k:ℝ) * (exp (t*x) - min (exp (t*x)) (k:ℝ)) ≤ _
  rcases le_total (exp (t*x)) (k:ℝ) with h|h
  · rw [min_eq_left h,sub_self,mul_zero]
    positivity
  · rw [min_eq_right h]
    nlinarith [mul_le_mul_of_nonneg_right h (exp_pos (t*x)).le]

theorem laplace_unique {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : ∀ t, Integrable (fun x => exp (t*x)) μ)
    (he : mgf id μ = mgf id ν) : μ = ν := by
  have hm := congrFun he 0
  rw [mgf_zero',mgf_zero'] at hm
  have hz : μ = 0 ↔ ν = 0 := by
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero (μ := ν),
      ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff (μ := ν), hm]
  have hu : integrableExpSet id μ = Set.univ := Set.eq_univ_of_forall fun t => hi t
  apply Measure.ext_of_complexMGF_id_eq
  funext z
  exact eqOn_complexMGF_of_mgf' he hz (by simp [hu])

variable {μ : ℕ → Measure ℝ} {f : ℝ → ℝ}

def finiteSequence (μ : ℕ → Measure ℝ) (hf : ∀ i, IsFiniteMeasure (μ i)) (n : ℕ) :
    FiniteMeasure ℝ := ⟨μ n,hf n⟩

theorem LaplaceLimit.tail (h : LaplaceLimit μ f) (i n : ℕ) :
    (μ i).real (Set.Icc (-(n:ℝ)) n)ᶜ ≤
      exp (-(n:ℝ)) * (mgf id (μ i) 1 + mgf id (μ i) (-1)) := by
  let _ := h.finite i
  let g := fun x : ℝ => exp ((1:ℝ)*x) + exp ((-1:ℝ)*x)
  have he := mul_meas_ge_le_integral_of_nonneg (f := g)
    (Eventually.of_forall (fun x => by unfold g; positivity)) ((h.int i 1).add (h.int i (-1))) (exp n)
  unfold g at he
  rw [integral_add (h.int i 1) (h.int i (-1))] at he
  rw [exp_neg,← div_eq_inv_mul,le_div_iff₀ (exp_pos _),mul_comm]
  apply le_trans _ he
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  refine measureReal_mono ?_
  intro x hx
  change exp n ≤ exp ((1:ℝ)*x) + exp ((-1:ℝ)*x)
  simp only [Set.mem_compl_iff,Set.mem_Icc,not_and_or,not_le] at hx
  rcases hx with h|h
  · apply le_add_of_nonneg_of_le (exp_pos _).le
    rw [exp_le_exp]; linarith
  · apply le_add_of_le_of_nonneg _ (exp_pos _).le
    rw [exp_le_exp]; linarith

theorem LaplaceLimit.compact (h : LaplaceLimit μ f) :
    ∃ K : Set (FiniteMeasure ℝ), IsCompact K ∧ ∀ i, finiteSequence μ h.finite i ∈ K := by
  obtain ⟨C,hC⟩ := (h.lim 0).bddAbove_range
  obtain ⟨A,hA⟩ := ((h.lim 1).add (h.lim (-1))).bddAbove_range
  let u := fun n : ℕ => (exp (-(n:ℝ)) * A).toNNReal
  have hu : Tendsto u atTop (𝓝 0) := by
    have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const A
    simpa only [Function.comp_def, zero_mul, Real.toNNReal_zero] using
      ((show Continuous Real.toNNReal by fun_prop).tendsto _).comp he
  refine ⟨_,isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C.toNNReal hu
    (fun n => isCompact_Icc (a := -(n:ℝ)) (b := (n:ℝ))) (.inl inferInstance),?_⟩
  intro i
  let _ := h.finite i
  constructor
  · have e : mgf id (μ i) 0 ≤ C := hC ⟨i,rfl⟩
    rw [mgf_zero'] at e
    apply NNReal.coe_le_coe.mp
    exact e.trans (Real.le_coe_toNNReal _)
  · intro n
    apply NNReal.coe_le_coe.mp
    apply le_trans _ (Real.le_coe_toNNReal _)
    exact (h.tail i n).trans (mul_le_mul_of_nonneg_left (hA ⟨i,rfl⟩) (exp_pos _).le)

theorem LaplaceLimit.truncated (h : LaplaceLimit μ f) {ν : FiniteMeasure ℝ}
    (hc : MapClusterPt ν atTop (finiteSequence μ h.finite)) (t : ℝ) (k : ℕ) :
    (∫ x, capExp t k x ∂(ν : Measure ℝ)) ≤ f t ∧
      k * (f t - ∫ x, capExp t k x ∂(ν : Measure ℝ)) ≤ f (2*t) := by
  rw [MapClusterPt,ClusterPt,← Filter.push_pull',map_neBot_iff] at hc
  let F := comap (finiteSequence μ h.finite) (𝓝 ν) ⊓ (atTop : Filter ℕ)
  let _ : F.NeBot := hc
  have hseq : Tendsto (finiteSequence μ h.finite) F (𝓝 ν) := tendsto_inf_left tendsto_comap
  have hbk : Tendsto (fun n => ∫ x, capExp t k x ∂(μ n)) F
      (𝓝 (∫ x, capExp t k x ∂(ν : Measure ℝ))) :=
    FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hseq (capExp t k)
  have ht : Tendsto (fun n => mgf id (μ n) t) F (𝓝 (f t)) := tendsto_inf_right (h.lim t)
  constructor
  · refine le_of_tendsto_of_tendsto hbk ht (Eventually.of_forall ?_)
    intro n
    let _ := h.finite n
    exact integral_mono ((capExp t k).integrable _) (h.int n t) fun x => (capExp_le t k x).2
  · refine le_of_tendsto_of_tendsto ((ht.sub hbk).const_mul (k:ℝ))
      (tendsto_inf_right (h.lim (2*t))) (Eventually.of_forall ?_)
    intro n
    let _ := h.finite n
    have hi := (h.int n t).sub ((capExp t k).integrable _)
    convert integral_mono (hi.const_mul (k:ℝ)) (h.int n (2*t)) (cap_error t k) using 1
    simp only [mgf,id_eq,integral_const_mul,Pi.sub_apply,integral_sub (h.int n t)
      ((capExp t k).integrable _)]
    rfl

theorem LaplaceLimit.cluster (h : LaplaceLimit μ f) {ν : FiniteMeasure ℝ}
    (hc : MapClusterPt ν atTop (finiteSequence μ h.finite)) :
    (∀ t : ℝ, Integrable (fun x => exp (t*x)) (ν : Measure ℝ)) ∧
    mgf id (ν : Measure ℝ) = f := by
  let ρ := (ν : Measure ℝ)
  have hcap (t : ℝ) (k : ℕ) : Integrable (capExp t k) ρ := (capExp t k).integrable _
  have hnn (t : ℝ) (k : ℕ) : 0 ≤ᵐ[ρ] (capExp t k : ℝ → ℝ) :=
    Eventually.of_forall fun x => (capExp_le t k x).1
  have hi (t : ℝ) : Integrable (fun x => exp (t*x)) ρ := by
    refine ⟨(by fun_prop : Continuous (fun x : ℝ => exp (t*x))).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (exp_pos _).le)]
    have he (x : ℝ) : ENNReal.ofReal (exp (t*x)) = ⨆ k, ENNReal.ofReal (capExp t k x) := by
      apply le_antisymm
      · obtain ⟨k,hk⟩ := exists_nat_ge (exp (t*x))
        apply le_iSup_of_le k
        exact le_of_eq (congrArg ENNReal.ofReal (min_eq_left hk).symm)
      · exact iSup_le fun k => ENNReal.ofReal_le_ofReal (capExp_le t k x).2
    simp_rw [he]
    rw [lintegral_iSup (fun k => (capExp t k).continuous.measurable.ennreal_ofReal) ?_]
    · refine lt_of_le_of_lt (iSup_le ?_) (ENNReal.ofReal_lt_top (r := f t))
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hcap t k) (hnn t k)]
      exact ENNReal.ofReal_le_ofReal (h.truncated hc t k).1
    · intro i j e x
      exact ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr e))
  refine ⟨hi,?_⟩
  funext t
  have ht : Tendsto (fun k : ℕ => ∫ x, capExp t k x ∂ρ) atTop (𝓝 (mgf id ρ t)) := by
    apply integral_tendsto_of_tendsto_of_monotone (hcap t) (hi t)
    · exact Eventually.of_forall fun x i j e => min_le_min le_rfl (Nat.cast_le.mpr e)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (exp (t*x)))] with k hk
      exact (min_eq_left hk).symm
  apply le_antisymm (le_of_tendsto ht (Eventually.of_forall fun k => (h.truncated hc t k).1))
  have hu : Tendsto (fun k : ℕ => f (2*t) / k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : f t - mgf id ρ t ≤ 0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.sub ht) hu
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [le_div_iff₀ (by positivity : (0:ℝ)<k), mul_comm]
    exact (h.truncated hc t k).2
  exact sub_nonpos.mp he

theorem LaplaceLimit.weak (h : LaplaceLimit μ f) :
    ∃ ν : Measure ℝ, WeakLimit μ ν ∧ (∀ t : ℝ, Integrable (fun x => exp (t*x)) ν) ∧
      mgf id ν = f := by
  obtain ⟨K,hK,hf⟩ := h.compact
  have he := Eventually.of_forall (f := atTop) hf
  obtain ⟨ν,hν,ht⟩ := hK.exists_mapClusterPt_of_frequently he.frequently
  have hc := h.cluster ht
  refine ⟨ν,⟨by infer_instance,?_⟩,hc⟩
  have hs : Tendsto (finiteSequence μ h.finite) atTop (𝓝 ν) := by
    refine hK.tendsto_nhds_of_unique_mapClusterPt he ?_
    intro x _ hx
    have hx' := h.cluster hx
    exact Subtype.ext (laplace_unique (μ := (x : Measure ℝ)) (ν := (ν : Measure ℝ)) hx'.1 (hx'.2.trans hc.2.symm))
  exact FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hs

end XXZ
