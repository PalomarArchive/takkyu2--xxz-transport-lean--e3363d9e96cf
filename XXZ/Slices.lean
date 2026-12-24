module

public import XXZ.Avoidance

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open ProbabilityTheory
open scoped ENNReal
variable {m : ℕ} {A B : Set (Fin m → ℝ)} {a b : ℝ}

def sliced (i : Fin m) (x : Fin m → ℝ) (A : Set (Fin m → ℝ)) :=
  {u : ℝ | Function.update x i u ∈ A}

theorem slice_formula {n : ℕ} (μ : Fin (n+1) → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : Fin (n+1)) {E : Set (Fin (n+1) → ℝ)}
    (he : MeasurableSet E) :
    Measure.pi μ E =
      ∫⁻ y : Fin n → ℝ, μ i (sliced i (i.insertNth (α := fun _ => ℝ) 0 y) E)
        ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
  have hp := (measurePreserving_piFinSuccAbove μ i).symm
  rw [← hp.measure_preimage he.nullMeasurableSet,
    Measure.prod_apply_symm (he.preimage e.symm.measurable)]
  refine lintegral_congr fun y => congrArg (μ i) ?_
  ext u
  change (i.insertNth (α := fun _ => ℝ) u y ∈ E) ↔ Function.update (i.insertNth 0 y) i u ∈ E
  have heq : Function.update (i.insertNth (α := fun _ => ℝ) 0 y) i u =
      i.insertNth (α := fun _ => ℝ) u y := by
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp
    | p k => simp [Fin.succAbove_ne]
  rw [heq]

theorem slice_compare (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin m) (hA : MeasurableSet A) (hB : MeasurableSet B) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, a * (μ i).real (sliced i x A) ≤ b * (μ i).real (sliced i x B)) :
    a * (Measure.pi μ).real A ≤ b * (Measure.pi μ).real B := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have e {u v : ℝ≥0∞} (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
        a * u.toReal ≤ b * v.toReal ↔ ENNReal.ofReal a * u ≤ ENNReal.ofReal b * v := by
      rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hu)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rw [Measure.real_def,Measure.real_def,e (measure_ne_top _ _) (measure_ne_top _ _),
      slice_formula μ i hA,slice_formula μ i hB,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal b) _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro y
    exact (e (measure_ne_top _ _) (measure_ne_top _ _)).mp (h _)

/-- The only single-coordinate distribution bound used for denominator estimates. -/
def Thin (μ : Measure ℝ) (D : ℝ) : Prop :=
  ∀ l r : ℝ, l ≤ r → μ.real (Set.Icc l r) ≤ D * (r-l)

theorem uniform_thin {l r D : ℝ} (hl : l < r) (hD : 1 ≤ D*(r-l)) :
    Thin (cond volume (Set.Icc l r)) D := by
  intro x y hxy
  have hr : 0 < r-l := sub_pos.mpr hl
  rw [Measure.real_def,cond_apply measurableSet_Icc,ENNReal.toReal_mul,ENNReal.toReal_inv,
    Real.volume_Icc, ENNReal.toReal_ofReal hr.le]
  apply le_trans (b := (r-l)⁻¹ * volume.real (Set.Icc x y))
  · exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right (by rw [Real.volume_Icc]; finiteness)) (by positivity)
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hxy)]
  exact mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hr).mpr (by linarith))
    (sub_nonneg.mpr hxy)

theorem Thin.diameter {μ : Measure ℝ} [IsFiniteMeasure μ] {D d : ℝ} (ht : Thin μ D)
    (hD : 0 ≤ D) (hd : 0 ≤ d) {s : Set ℝ} (hs : ∀ x ∈ s, ∀ y ∈ s, x-y ≤ d) :
    μ.real s ≤ D*d := by
  rcases s.eq_empty_or_nonempty with rfl|hne
  · rw [measureReal_empty]; positivity
  obtain ⟨z,hz⟩ := hne
  have hb : BddBelow s := ⟨z-d,fun y hy => sub_le_comm.mp (hs z hz y hy)⟩
  have he : s ⊆ Set.Icc (sInf s) (sInf s+d) := by
    intro x hx
    refine ⟨csInf_le hb hx,?_⟩
    exact sub_le_iff_le_add.mp (le_csInf ⟨z,hz⟩ fun y hy => sub_le_comm.mp (hs x hx y hy))
  exact (measureReal_mono he).trans ((ht _ _ (by linarith)).trans_eq (by ring))

theorem OnSites.sliced (i : Fin m) {S : Finset (Fin m)} (h : OnSites S A) (hi : i ∉ S)
    (x : Fin m → ℝ) (u : ℝ) : u ∈ XXZ.sliced i x A ↔ x ∈ A := by
  apply h
  intro j hj
  exact Function.update_of_ne (by rintro rfl; contradiction) _ _

/-- Single-coordinate Fubini step in which the remaining event `B` may depend on
all coordinates except the pivot. -/
theorem pivot_step (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin m) {S : Finset (Fin m)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hs : OnSites S B) (hi : i ∉ S) {δ : ℝ} (hd : 0 ≤ δ)
    (ha : ∀ x, (μ i).real (sliced i x A) ≤ δ) :
    (Measure.pi μ).real (A ∩ B) ≤ δ * (Measure.pi μ).real B := by
  rw [← one_mul ((Measure.pi μ).real _)]
  apply slice_compare μ i (hA.inter hB) hB zero_le_one hd
  intro x
  rw [one_mul]
  by_cases hx : x ∈ B
  · have he : sliced i x B = Set.univ := Set.eq_univ_of_forall fun u => (hs.sliced i hi x u).mpr hx
    rw [he,probReal_univ,mul_one]
    exact (measureReal_mono (show sliced i x (A ∩ B) ⊆ sliced i x A from fun _ hu => hu.1)).trans
      (ha x)
  have he : sliced i x (A ∩ B) = ∅ := Set.eq_empty_of_forall_notMem fun u hu =>
    hx ((hs.sliced i hi x u).mp hu.2)
  rw [he, measureReal_empty]
  exact mul_nonneg hd measureReal_nonneg

def resonance (d : (Fin m → ℝ) → ℝ) (ε : ℝ) := {x | |d x| ≤ 2*ε}

def Steep (d : (Fin m → ℝ) → ℝ) (i : Fin m) : Prop :=
  ∀ x : Fin m → ℝ, ∀ u v : ℝ, |u-v| ≤
    2 * |d (Function.update x i u) - d (Function.update x i v)|

theorem Steep.slice {i : Fin m} {d : (Fin m → ℝ) → ℝ} (hs : Steep d i)
    {ε : ℝ} (he : 0 ≤ ε) {μ : Measure ℝ} [IsFiniteMeasure μ] (ht : Thin μ 2)
    (x : Fin m → ℝ) : μ.real (sliced i x (resonance d ε)) ≤ 16*ε := by
  rw [show 16*ε=2*(8*ε) by ring]
  apply ht.diameter (by norm_num) (by positivity)
  intro u hu v hv
  change |d (Function.update x i u)| ≤ 2*ε at hu
  change |d (Function.update x i v)| ≤ 2*ε at hv
  linarith [le_abs_self (u-v),hs x u v,abs_sub (d (Function.update x i u)) (d (Function.update x i v))]

/-- Disjointness is only required of an earlier pivot and every later support. -/
structure Mark (m : ℕ) where
  support : Finset (Fin m)
  pivot : Fin m
  weight : ℝ
  weight_one : 1 ≤ weight
  gap : (Fin m → ℝ) → ℝ
  meas : Measurable gap
  uses : ∀ x y, (∀ i ∈ support, x i = y i) → gap x = gap y
  slope : Steep gap pivot

namespace Mark

variable (lam : ℝ)

def event (z : Mark m) := resonance z.gap (Real.exp (-lam*z.weight))
def simultaneous (l : List (Mark m)) := {x | ∀ z ∈ l, x ∈ event lam z}
def supportAll (l : List (Mark m)) := (l.map support).foldr (· ∪ ·) ∅
def ordered (x y : Mark m) := x.pivot ∉ y.support

theorem mem_supportAll (i : Fin m) (l : List (Mark m)) :
    i ∈ supportAll l ↔ ∃ z ∈ l, i ∈ z.support := by
  induction l with
  | nil => simp [supportAll]
  | cons z l ih =>
    change i ∈ z.support ∪ supportAll l ↔ _
    simp [ih]

theorem localized (l : List (Mark m)) : OnSites (supportAll l) (simultaneous lam l) := by
  intro x y he
  simp only [simultaneous, Set.mem_ofPred_eq]
  refine forall_congr' fun z => forall_congr' fun hz => ?_
  simp only [event,resonance,Set.mem_ofPred_eq,
    z.uses x y (fun i hi => he i ((mem_supportAll i l).mpr ⟨z,hz,hi⟩))]

theorem measurable (z : Mark m) : MeasurableSet (event lam z) :=
  measurableSet_le z.meas.abs measurable_const

theorem cons (z : Mark m) (l : List (Mark m)) :
    simultaneous lam (z::l) = event lam z ∩ simultaneous lam l := by
  ext; simp [simultaneous]

theorem measurable_all (l : List (Mark m)) : MeasurableSet (simultaneous lam l) := by
  induction l with
  | nil => simp [simultaneous]
  | cons z l ih => rw [cons]; exact (measurable lam z).inter ih

theorem probability (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ht : ∀ i, Thin (μ i) 2) {l : List (Mark m)} (ho : l.Pairwise ordered) :
    (Measure.pi μ).real (simultaneous lam l) ≤ Real.exp (-(lam-3) * (l.map weight).sum) := by
  induction l with
  | nil => simp [simultaneous]
  | cons z l ih =>
    obtain ⟨hz,hl⟩ := List.pairwise_cons.mp ho
    have he : z.pivot ∉ supportAll l := by
      rw [mem_supportAll]
      exact fun ⟨u,hu,hv⟩ => (hz u hu) hv
    rw [cons]
    apply (pivot_step μ z.pivot (measurable _ _) (measurable_all _ _) (localized _ _) he
      (by positivity : 0 ≤ 16 * Real.exp (-lam*z.weight))
      (z.slope.slice (Real.exp_pos _).le (ht z.pivot))).trans
    have hp : (16:ℝ) ≤ Real.exp (3*z.weight) := by
      refine le_trans ?_ (Real.exp_le_exp.mpr
        (show (3:ℝ) ≤ 3*z.weight by linarith [z.weight_one]))
      rw [show (3:ℝ)=1+1+1 by norm_num,Real.exp_add,Real.exp_add]
      nlinarith [Real.exp_one_gt_d9, pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
        (show (2.7:ℝ) ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 3]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le)
      (ih hl) measureReal_nonneg (by positivity)).trans_eq
    rw [← Real.exp_add,← Real.exp_add,List.map_cons,List.sum_cons]
    congr 1
    ring

end Mark

end XXZ
