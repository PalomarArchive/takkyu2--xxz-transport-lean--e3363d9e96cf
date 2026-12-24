module

public import XXZ.Sampling

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


/-- Compares a full length-`L` sum against a shifted interior sum of length
`L - m` whose dropped ends occupy `m` sites in total. -/
theorem compare_sums {f g : ℕ → ℝ} {L m p : ℕ} {K δ : ℝ}
    (hp : p ≤ m) (hm : m ≤ L) (hδ : 0 ≤ δ)
    (hb : ∀ i < L, |f i| ≤ K) (he : ∀ i < L-m, |f (p+i) - g i| ≤ δ) :
    |(∑ i ∈ range L, f i) - ∑ i ∈ range (L-m), g i| ≤ m*K + L*δ := by
  have hs : Ico p (p+(L-m)) ⊆ range L := by
    intro i hi
    rw [mem_Ico] at hi
    rw [mem_range]
    omega
  have ha : |(∑ i ∈ range L, f i) - ∑ i ∈ Ico p (p+(L-m)), f i| ≤ m*K := by
    rw [← sum_sdiff_eq_sub hs]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_card_nsmul _ _ _ (fun i hi => hb i (mem_range.mp (mem_sdiff.mp hi).1))).trans_eq
    rw [nsmul_eq_mul,card_sdiff_of_subset hs,card_range,Nat.card_Ico,
      show L-(p+(L-m)-p) = m by omega]
  refine (abs_sub_le _ _ _).trans (add_le_add ha ?_)
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, ← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun i hi => he i (mem_range.mp hi))).trans
  rw [nsmul_eq_mul,card_range]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hδ

theorem short_average {g : ℕ → ℝ} {c : ℝ} (h : Tendsto (avgUp g) atTop (𝓝 c)) (m : ℕ) :
    Tendsto (fun L : ℕ => (∑ i ∈ range (L-m), g i) / L) atTop (𝓝 c) := by
  have hr : Tendsto (fun L : ℕ => ((L-m : ℕ) : ℝ) / L) atTop (𝓝 1) := by
    have ha := tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))
    have hf := ha.sub ((tendsto_const_nhds (x := (m:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at hf
    apply hf.congr'
    filter_upwards [eventually_gt_atTop m] with L hL
    have hp : (L:ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    rw [Nat.cast_sub hL.le,sub_div,div_self hp]
  have he := (h.comp (tendsto_sub_atTop_nat m)).mul hr
  rw [mul_one] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop m] with L hL
  have hp : ((L-m:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : L-m ≠ 0)
  simp only [Function.comp_apply,avgUp]
  field_simp

theorem compare_average {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {p m : ℕ} {K δ ε c : ℝ}
    (hp : p ≤ m) (hδ : 0 ≤ δ) (heps : δ < ε)
    (hb : ∀ L i, i < L → |f L i| ≤ K)
    (he : ∀ L i, i < L-m → |f L (p+i) - g i| ≤ δ)
    (hg : Tendsto (avgUp g) atTop (𝓝 c)) :
    ∀ᶠ L in atTop, |avgUp (f L) L - c| < ε := by
  have ht : Tendsto (fun L : ℕ => (m:ℝ)*K/L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht' := (short_average hg m).sub_const c
  rw [sub_self] at ht'
  have hc := ((ht.add_const δ).add ht'.abs)
  rw [zero_add,abs_zero,add_zero] at hc
  filter_upwards [eventually_gt_atTop m,hc.eventually (gt_mem_nhds heps)] with L hL hf
  have hL' : 0 < (L:ℝ) := by exact_mod_cast (by omega : 0 < L)
  apply lt_of_le_of_lt _ hf
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
  rw [avgUp,← sub_div,abs_div,abs_of_pos hL']
  apply (div_le_div_of_nonneg_right
    (compare_sums hp hL.le hδ (hb L) (he L)) hL'.le).trans_eq
  rw [add_div,mul_div_cancel_left₀ _ hL'.ne']

theorem common_real_limit {S : Type} {P : S → Prop} {f : S → ℕ → ℝ}
    (ha : ∀ ε > 0, ∃ c : ℝ, ∀ s, P s → ∀ᶠ L in atTop, |f s L - c| < ε) :
    ∃ a : ℝ, ∀ s, P s → Tendsto (f s) atTop (𝓝 a) := by
  by_cases hh : ∃ s, P s
  case neg =>
    exact ⟨0,fun s hs => (hh ⟨s,hs⟩).elim⟩
  obtain ⟨s₀,hs₀⟩ := hh
  have hc : CauchySeq (f s₀) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨c,hc⟩ := ha (ε/2) (by positivity)
    obtain ⟨N,hN⟩ := eventually_atTop.1 (hc s₀ hs₀)
    refine ⟨N,fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    refine (abs_sub_le _ c _).trans_lt ?_
    rw [abs_sub_comm c]
    linarith [hN m hm,hN n hn]
  obtain ⟨a,ha'⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a,fun s hs => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨c,hc⟩ := ha (ε/3) (by positivity)
  filter_upwards [hc s hs,hc s₀ hs₀,Metric.tendsto_nhds.mp ha' (ε/3) (by positivity)]
    with n hn hm hp
  rw [Real.dist_eq] at hp ⊢
  refine (abs_sub_le _ c _).trans_lt ?_
  rw [abs_sub_comm c]
  linarith [abs_sub_le a (f s₀ n) c,abs_sub_comm a (f s₀ n)]

/-- A diagonal of a square array is indexed by its leftmost site. -/
def diagonalTerm (A : ℕ → ℕ → ℕ → ℝ) (i j L x : ℕ) : ℝ :=
  if x+max i j < L then A L (x+i+1) (x+j+1) else 0

def diagonalAvg (A : ℕ → ℕ → ℕ → ℝ) (i j L : ℕ) :=
  avgUp (diagonalTerm A i j L) L

def padding (n : ℕ) := buffer n+n+3
def wordSize (i j n : ℕ) := 2*padding n + max i j + 2

variable {J Δ W β : ℝ} {h : ℕ → ℝ} (u v t : ℝ)

theorem term_bound (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β) (i j L x : ℕ) :
    |diagonalTerm (kernel J Δ h β u v t) i j L x| ≤
      3 * pairCost J Δ W u v t * envelope (maxFactor J Δ W β) (Nat.dist i j) := by
  have he := envelope_nonneg (maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) hβ) (Nat.dist i j)
  have hp := pairCost_nonneg J Δ u v t W
  rw [diagonalTerm]
  split
  · have hf := kernel_decay J Δ u v t hh ⟨hβ,le_rfl⟩ (Nat.succ_pos (x+i))
      (show x+i+1 ≤ L by omega) (show x+j+1 ≤ L by omega)
    rw [show Nat.dist (x+i+1) (x+j+1) = Nat.dist i j by unfold Nat.dist; omega] at hf
    exact hf
  rw [abs_zero]
  positivity

theorem term_error {i j L n x : ℕ} (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β)
    (hx : x < L-wordSize i j n) :
    |diagonalTerm (kernel J Δ h β u v t) i j L (padding n + x) -
      reading J Δ β u v t (wordSize i j n) (padding n+i+1) (padding n+j+1) n
        (window (wordSize i j n) x h)| ≤
      pairError (maxFactor J Δ W β) (pairCost J Δ W u v t) n := by
  let m := wordSize i j n
  have hm : 0 < m := by unfold m wordSize; omega
  have hb : x+m ≤ L := by unfold m; omega
  have hh' := from_window x m h
  have he : padding n = buffer n+n+3 := rfl
  have hs : m = 2*padding n + max i j + 2 := rfl
  rw [diagonalTerm, ite_eq_left (show padding n+x+max i j < L by omega),reading,
    ← embed_state hb J Δ hh' hm,embed_trimmed hb J Δ hh' (by omega) (by omega) (by omega)
      (by omega),show padding n+x+i+1 = x+(padding n+i+1) by omega,
      show padding n+x+j+1 = x+(padding n+j+1) by omega]
  exact kernel_window J Δ u v t hh ⟨hβ,le_rfl⟩ hb (by omega) (by omega) (by omega) (by omega)

theorem diagonal_limit (J Δ : ℝ) (hw : 0 < W) (hβ : 0 ≤ β) (i j : ℕ) :
    ∃ c : ℝ, ∀ h, Representative J Δ W h →
      Tendsto (diagonalAvg (kernel J Δ h β u v t) i j) atTop (𝓝 c) := by
  apply common_real_limit
  intro ε hε
  have hm := maxFactor_one J Δ hw.le hβ
  have he := pairError_zero (P := pairCost J Δ W u v t) hm
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds hε)).exists
  have hp : 0 ≤ pairError (maxFactor J Δ W β) (pairCost J Δ W u v t) n := by
    have := pairCost_nonneg J Δ u v t W
    have := impact_nonneg hm
    have := (ratio_range hm).1
    unfold pairError
    positivity
  let m := wordSize i j n
  have hl : 0 < m := by unfold m wordSize; omega
  refine ⟨∫ z, reading J Δ β u v t m (padding n+i+1) (padding n+j+1) n z ∂boxLaw W m,?_⟩
  intro h hs
  exact compare_average (p := padding n) (m := m) (by unfold m wordSize; omega) hp hn
    (fun L x _ => term_bound u v t hs.bounded hβ i j L x)
    (fun _ _ hx => term_error u v t hs.bounded hβ hx)
    (hs.sampled m hl _ _ _ β u v t)

theorem diagonal_bound {i j L : ℕ} (hh : ∀ x, |h x| ≤ W) (hβ : 0 ≤ β) (hL : 0 < L) :
    |diagonalAvg (kernel J Δ h β u v t) i j L| ≤
      3 * pairCost J Δ W u v t * envelope (maxFactor J Δ W β) (Nat.dist i j) := by
  rw [diagonalAvg,avgUp,abs_div,abs_of_nonneg (Nat.cast_nonneg L : (0:ℝ) ≤ L),div_le_iff₀ (by positivity : (0:ℝ)<L)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun x _ => term_bound u v t hh hβ i j L x)).trans_eq
  rw [nsmul_eq_mul,card_range,mul_comm]

end XXZ
