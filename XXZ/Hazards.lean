module

public import XXZ.Slices

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real ProbabilityTheory
open scoped ENNReal

theorem real_union_series {α ι : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    [Countable ι] {f : ι → Set α} {w : ι → ℝ} (hw : Summable w)
    (he : ∀ i, μ.real (f i) ≤ w i) :
    μ.real (⋃ i, f i) ≤ ∑' i, w i := by
  have hp (i) : 0 ≤ w i := measureReal_nonneg.trans (he i)
  have ha : μ (⋃ i, f i) ≤ ENNReal.ofReal (∑' i, w i) := by
    rw [ENNReal.ofReal_tsum_of_nonneg hp hw]
    apply (measure_iUnion_le f).trans
    apply tsum_le_tsum
    intro i
    have ht := ENNReal.ofReal_le_ofReal (he i)
    rwa [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ha).trans_eq
    (ENNReal.toReal_ofReal (tsum_nonneg hp))

def wave (k : ℕ) := (5/4:ℝ)^k
def radius (k : ℕ) := ⌊wave k / 28⌋₊
def fee (lam : ℝ) (k : ℕ) := exp (-lam*wave k)

theorem wave_step (k : ℕ) : wave (k+1) = 5/4 * wave k := by rw [wave,wave,pow_succ']

theorem wave_linear (k : ℕ) : 1 + k/4 ≤ wave k := by
  simpa only [wave,show (1:ℝ)+1/4=5/4 by norm_num,div_eq_mul_one_div (k:ℝ)] using
    one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/4) k

theorem wave_one (k : ℕ) : 1 ≤ wave k := by linarith [wave_linear k,Nat.cast_nonneg (α := ℝ) k]

theorem radius_lower (k : ℕ) : wave k < 28*(radius k + 1 : ℝ) := by
  have := Nat.lt_floor_add_one (wave k / 28)
  unfold radius
  linarith

theorem radius_upper (k : ℕ) : 28*(radius k:ℝ) ≤ wave k := by
  have := Nat.floor_le (show 0 ≤ wave k / 28 by linarith [wave_one k])
  unfold radius
  linarith

variable {lam : ℝ}

theorem rare_cost (hl : 64 ≤ lam) : exp (-lam/8) ≤ 1/2 := by
  apply le_trans (exp_le_exp.mpr (show -lam/8 ≤ -2 by linarith))
  linarith [exp_neg_two_le]

theorem short_exponent {k l : ℕ} (hl : 64 ≤ lam) (hw : (l:ℝ)-1 < 15*wave k) :
    (2*l+4:ℝ)*log 2 - lam*wave k ≤ -lam/8 - 2*l - (k+1:ℝ)*log 2 := by
  have he : log 2 ≤ 7/10 := by linarith [log_two_lt_d9]
  have h₁ := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ 2*l+4 by positivity)
  have h₂ := mul_le_mul_of_nonneg_left he (show (0:ℝ) ≤ k+1 by positivity)
  have ha := mul_le_mul_of_nonneg_right (show (64:ℝ) ≤ lam from hl)
    (show 0 ≤ wave k-1/8 by linarith [wave_one k])
  by_cases h : k = 0
  · subst k
    simp only [wave,pow_zero,Nat.cast_zero] at *
    have hn : l < 16 := by exact_mod_cast (show (l:ℝ)<16 by linarith)
    have ht : (l:ℝ) ≤ 15 := by exact_mod_cast (show l ≤ 15 by omega)
    linarith
  have hn : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  linarith [wave_linear k]

def rare (lam : ℝ) (l : ℕ) := exp (-lam/8) * exp (-2*l)

theorem short_cost {k l : ℕ} (hl : 64 ≤ lam) (hw : (l:ℝ)-1 < 15*wave k) :
    (4:ℝ)^l * (16 * fee lam k) ≤ (rare lam l / 2) * (1/2)^k := by
  have he := exp_le_exp.mpr (short_exponent hl hw)
  have h₁ : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have h₂ : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
  rw [show (2*l+4:ℝ)*log 2 - lam*wave k =
      (l:ℝ)*log 4 + (log 16 + -lam*wave k) by rw [h₁,h₂]; ring,
    show -lam/8 - 2*l - (k+1:ℝ)*log 2 =
      (-lam/8 + -2*l) - (log 2+(k:ℝ)*log 2) by ring,exp_add,exp_nat_mul,exp_add,
    exp_sub,exp_add,exp_add,exp_nat_mul,
    exp_log (by norm_num : (0:ℝ) < 2), exp_log (by norm_num : (0:ℝ) < 4),
    exp_log (by norm_num : (0:ℝ) < 16)] at he
  exact he.trans_eq (by unfold rare; rw [one_div,inv_pow]; ring)

variable {m : ℕ} {μ : Fin m → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]

theorem Mark.probability_one (ht : ∀ i, Thin (μ i) 2) (z : Mark m) :
    (Measure.pi μ).real (z.event lam) ≤ 16 * exp (-lam*z.weight) := by
  have hs := pivot_step μ z.pivot (z.measurable lam) MeasurableSet.univ
    (S := ∅) (fun _ _ _ => by simp) (by simp)
    (by positivity : 0 ≤ 16*exp (-lam*z.weight))
    (z.slope.slice (exp_pos _).le (ht z.pivot))
  simpa using hs

theorem short_bound (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) {l : ℕ}
    (f : ℕ → Finset (Mark m)) (hc : ∀ k, #(f k) ≤ 4^l)
    (hw : ∀ k, ∀ z ∈ f k, z.weight = wave k ∧ (l:ℝ)-1 < 15*wave k) :
    (Measure.pi μ).real (⋃ k, ⋃ z ∈ f k, z.event lam) ≤ rare lam l := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left
    (rare lam l / 2)
  apply le_trans _ (show _ ≤ rare lam l from hg.tsum_eq.trans (by ring) |>.le)
  apply real_union_series hg.summable
  intro k
  rcases (f k).eq_empty_or_nonempty with he|⟨z,hz⟩
  · simp only [he,Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,measureReal_empty]
    unfold rare
    positivity
  apply (measureReal_biUnion_finset_le _ _).trans
  apply le_trans _ (short_cost hl (hw k z hz).2)
  have hb : ∀ z ∈ f k, (Measure.pi μ).real (Mark.event lam z) ≤ 16 * fee lam k := by
    intro z hz
    simpa only [(hw k z hz).1,fee] using Mark.probability_one (lam := lam) ht z
  apply (sum_le_card_nsmul _ _ _ hb).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc k) (by unfold fee; positivity)

/-- Natural logarithm of the inverse reference weight assigned to a long
resonance record of parameters `(P, T, Y)` on an interval of length `l`. -/
def recordCost (P T Y : ℝ) (l : ℕ) :=
  (52/3)*P + (12/25)*T - 2*((l:ℝ)-1) + 7*Y

theorem long_exponent {P T Y : ℝ} {l : ℕ} (hl : 64 ≤ lam)
    (hT : 0 ≤ T) (_hP : 0 ≤ P) (he : 16 ≤ l) (hg : (l:ℝ)-1 ≤ P+T/14)
    (hY : 1 ≤ Y) (hf : P/3+T/100 ≤ Y) :
    recordCost P T Y l + lam/8 + 2*l ≤ (lam-3)*Y := by
  have hle : (16:ℝ) ≤ l := by exact_mod_cast he
  have h₁ := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hY)
  unfold recordCost
  linarith

/-- Only the selected marks are tested. No distributional assumption is made
about the discarded descendants of a record. -/
structure LongRecord (m l : ℕ) where
  marks : List (Mark m)
  order : marks.Pairwise Mark.ordered
  P : ℝ
  T : ℝ
  Hp : 0 ≤ P
  Ht : 0 ≤ T
  size : 16 ≤ l
  covered : (l:ℝ)-1 ≤ P+T/14
  nontrivial : 1 ≤ (marks.map Mark.weight).sum
  excess : P/3 + T/100 < (marks.map Mark.weight).sum

namespace LongRecord
variable {l : ℕ}

def reference (r : LongRecord m l) :=
  exp (-recordCost r.P r.T (r.marks.map Mark.weight).sum l)

theorem cost_bound (r : LongRecord m l) (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) :
    (Measure.pi μ).real (Mark.simultaneous lam r.marks) ≤ rare lam l * r.reference := by
  apply (Mark.probability lam μ ht r.order).trans
  rw [rare,reference,← exp_add,← exp_add,exp_le_exp]
  linarith [long_exponent hl r.Ht r.Hp r.size r.covered r.nontrivial r.excess.le]

theorem union_bound {ι : Type} [Countable ι] (r : ι → LongRecord m l)
    (hs : ∀ s : Finset ι, ∑ i ∈ s, (r i).reference ≤ 1)
    (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) :
    (Measure.pi μ).real (⋃ i, Mark.simultaneous lam (r i).marks) ≤ rare lam l := by
  have hp : 0 ≤ fun i => (r i).reference := fun _ => (exp_pos _).le
  have hf := summable_of_sum_le hp hs
  apply (real_union_series (hf.mul_left (rare lam l)) (fun i => (r i).cost_bound ht hl)).trans
  rw [tsum_mul_left]
  exact mul_le_of_le_one_right (by unfold rare; positivity) (hf.tsum_le_of_sum_le hs)

end LongRecord

structure Catalogue (lam : ℝ) (m a b : ℕ) where
  short : ℕ → Finset (Mark m)
  count : ∀ k, #(short k) ≤ 4^(b-a)
  frequencies : ∀ k, ∀ z ∈ short k, z.weight = wave k ∧ ((b-a:ℕ):ℝ)-1 < 15*wave k
  inside : ∀ k, ∀ z ∈ short k, z.support ⊆ sites m a b
  keys : Set ℕ
  long : keys → LongRecord m (b-a)
  confined : ∀ i, Mark.supportAll (long i).marks ⊆ sites m a b
  mass : ∀ s : Finset keys, ∑ i ∈ s, (long i).reference ≤ 1

namespace Catalogue
variable {a b : ℕ} (c : Catalogue lam m a b)

def bad : Set (Fin m → ℝ) :=
  (⋃ k, ⋃ z ∈ c.short k, z.event lam) ∪ ⋃ i, Mark.simultaneous lam (c.long i).marks

theorem measurable : MeasurableSet c.bad :=
  (MeasurableSet.iUnion fun k => MeasurableSet.biUnion (c.short k).countable_toSet
    (fun z _ => Mark.measurable lam z)).union
    (MeasurableSet.iUnion fun i => Mark.measurable_all lam (c.long i).marks)

theorem local_event : OnSites (sites m a b) c.bad := by
  intro x y he
  simp only [bad,Set.mem_union,Set.mem_iUnion]
  refine or_congr (exists_congr fun k => exists_congr fun z =>
    exists_congr fun hz => ?_) (exists_congr fun i =>
      Mark.localized _ _ _ _ fun j hj => he j (c.confined i hj))
  simp only [Mark.event,resonance,Set.mem_ofPred_eq,
    z.uses x y (fun j hj => he j (c.inside k z hz hj))]

theorem estimate (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam) :
    (Measure.pi μ).real c.bad ≤ 2*exp (-lam/8) * exp (-2*((b-a:ℕ):ℝ)) := by
  apply (measureReal_union_le _ _).trans
  exact (add_le_add (short_bound ht hl c.short c.count c.frequencies)
    (LongRecord.union_bound c.long c.mass ht hl)).trans_eq (by unfold rare; ring)

end Catalogue

theorem catalogue_success (ht : ∀ i, Thin (μ i) 2) (hl : 64 ≤ lam)
    (c : ∀ a b, Catalogue lam m a b) :
    exp (-exp (-lam/8)*m) ≤ (Measure.pi μ).real (avoid (fun a b => (c a b).bad) m) :=
  avoidance (exp_pos _).le (rare_cost hl) μ (fun a b _ _ => (c a b).measurable)
    (fun a b _ _ => (c a b).local_event) (fun a b _ _ => (c a b).estimate ht hl)

end XXZ
