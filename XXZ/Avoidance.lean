module

public import XXZ.Disorder

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real ProbabilityTheory

/-- An event that can be decided from a given coordinate set. -/
def OnSites {m : ℕ} (S : Finset (Fin m)) (A : Set (Fin m → ℝ)) : Prop :=
  ∀ x y : Fin m → ℝ, (∀ i ∈ S, x i = y i) → (x ∈ A ↔ y ∈ A)

def sites (m a b : ℕ) := univ.filter fun i : Fin m => a ≤ i.val ∧ i.val < b

@[simp] theorem mem_sites {m a b : ℕ} {i : Fin m} :
    i ∈ sites m a b ↔ a ≤ i.val ∧ i.val < b := by simp [sites]

variable {m : ℕ} {S T : Finset (Fin m)} {A B : Set (Fin m → ℝ)}

theorem OnSites.measurable (hA : OnSites S A) (hm : MeasurableSet A) :
    ∃ s : Set (S → ℝ), MeasurableSet s ∧ A = (fun x : Fin m → ℝ => fun i : S => x i) ⁻¹' s := by
  let ext : (S → ℝ) → Fin m → ℝ := fun x i => if h : i ∈ S then x ⟨i,h⟩ else 0
  have he : Measurable ext := by
    apply Measurable.of_eval
    intro i
    unfold ext
    split <;> fun_prop
  refine ⟨ext ⁻¹' A, hm.preimage he,?_⟩
  ext x
  exact hA _ _ (fun i hi => by simp [ext,hi])

theorem OnSites.indep (hA : OnSites S A) (hB : OnSites T B) (hd : Disjoint S T)
    (ha : MeasurableSet A) (hb : MeasurableSet B)
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).real (A ∩ B) = (Measure.pi μ).real A * (Measure.pi μ).real B := by
  obtain ⟨s,hs,rfl⟩ := hA.measurable ha
  obtain ⟨t,ht,rfl⟩ := hB.measurable hb
  have hi : iIndepFun (fun (i : Fin m) (x : Fin m → ℝ) => x i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hf := (hi.indepFun_finset S T hd (fun i => measurable_pi_apply i)).measure_inter_preimage_eq_mul
    s t hs ht
  exact (congrArg ENNReal.toReal hf).trans ENNReal.toReal_mul

abbrev Hazards (m : ℕ) := ℕ → ℕ → Set (Fin m → ℝ)

def avoid (R : Hazards m) (n : ℕ) :=
  {x : Fin m → ℝ | ∀ i j : ℕ, i < j → j ≤ n → x ∉ R i j}

theorem avoid_measurable {R : Hazards m} {n : ℕ}
    (hr : ∀ i j, i < j → j ≤ n → MeasurableSet (R i j)) :
    MeasurableSet (avoid R n) := by
  have e : avoid R n = ⋂ i, ⋂ j, ⋂ (_ : i < j), ⋂ (_ : j ≤ n), (R i j)ᶜ := by
    ext; simp [avoid]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun hi => MeasurableSet.iInter fun hj => (hr i j hi hj).compl

theorem avoid_uses {R : Hazards m} {n : ℕ}
    (hr : ∀ i j, i < j → j ≤ n → OnSites (sites m i j) (R i j)) :
    OnSites (sites m 0 n) (avoid R n) := by
  intro x y he
  simp only [avoid,Set.mem_ofPred_eq]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun hi =>
    forall_congr' fun hj => not_congr (hr i j hi hj x y ?_)
  exact fun k hk => he k (mem_sites.mpr ⟨Nat.zero_le _,(mem_sites.mp hk).2.trans_le hj⟩)

theorem avoid_cover (R : Hazards m) (n : ℕ) :
    avoid R n ⊆ avoid R (n+1) ∪ ⋃ j ∈ range (n+1), avoid R (n-j) ∩ R (n-j) (n+1) := by
  intro x hx
  by_cases h : x ∈ avoid R (n+1)
  · exact Or.inl h
  simp only [avoid,Set.mem_ofPred_eq] at h
  push Not at h
  obtain ⟨i,l,hi,hl,he⟩ := h
  have e : l = n+1 := by
    by_contra hn
    exact hx i l hi (by omega) he
  subst l
  refine Or.inr (Set.mem_iUnion₂.mpr ⟨n-i,mem_range.mpr (by omega),?_⟩)
  rw [show n-(n-i)=i by omega]
  exact ⟨fun a b ha hb => hx a b ha (by omega),he⟩

theorem avoid_step {R : Hazards m} {n : ℕ}
    (hm : ∀ i j, i < j → j ≤ n+1 → MeasurableSet (R i j))
    (hr : ∀ i j, i < j → j ≤ n+1 → OnSites (sites m i j) (R i j))
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.pi μ).real (avoid R n) ≤ (Measure.pi μ).real (avoid R (n+1)) +
      ∑ j ∈ range (n+1), (Measure.pi μ).real (avoid R (n-j)) *
        (Measure.pi μ).real (R (n-j) (n+1)) := by
  apply (measureReal_mono (μ := Measure.pi μ) (avoid_cover R n)).trans
  apply (measureReal_union_le _ _).trans
  apply add_le_add_right
  apply (measureReal_biUnion_finset_le _ _).trans
  apply sum_le_sum
  intro j _
  have h₁ : n-j < n+1 := by omega
  apply le_of_eq
  exact (avoid_uses (n := n-j) (fun i l hi hl => hr i l hi (by omega))).indep
    (hr _ _ h₁ le_rfl) (by
      apply Finset.disjoint_left.mpr
      simp only [mem_sites]
      omega)
    (avoid_measurable fun i l hi hl => hm i l hi (by omega)) (hm _ _ h₁ le_rfl) μ

theorem exp_neg_two_le : exp (-2) ≤ 1/6 := by
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/6),
    show (2:ℝ)=1+1 by norm_num, exp_add]
  norm_num
  nlinarith [Real.exp_one_gt_d9]

theorem exp_half_cost {a : ℝ} (ha : a ≤ 1/2) (j : ℕ) :
    exp (a*j) * exp (-2 * (j+1:ℝ)) ≤ 1/6 * (1/2)^j := by
  have he : exp (a-2) ≤ 1/2 := by
    apply le_trans (exp_le_exp.mpr (show a-2 ≤ -1 by linarith))
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num : (0:ℝ)<1/2)]
    norm_num
    linarith [Real.exp_one_gt_d9]
  rw [← exp_add, show a*j + -2 * (j+1:ℝ) = -2 + (j:ℝ)*(a-2) by ring,exp_add,exp_nat_mul]
  exact mul_le_mul exp_neg_two_le (pow_le_pow_left₀ (exp_pos _).le he _) (by positivity)
    (by norm_num)

theorem exp_survival {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    exp (-a) + 2*a/3 ≤ 1 := by
  rw [exp_neg]
  have he : (exp a)⁻¹ ≤ (1+a)⁻¹ :=
    inv_anti₀ (by positivity : 0 < 1+a) (by linarith [add_one_le_exp a])
  suffices (1+a)⁻¹ ≤ 1-2*a/3 by linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity : 0 < 1+a)]
  nlinarith

theorem survival_back {p : ℕ → ℝ} {n : ℕ} {a : ℝ}
    (hs : ∀ i < n, exp (-a) * p i ≤ p (i+1)) (j : ℕ) (hj : j ≤ n) :
    p (n-j) ≤ exp (a*j) * p n := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hs (n-(j+1)) (by omega)
    rw [show n-(j+1)+1 = n-j by omega] at h
    have he := mul_le_mul_of_nonneg_left (h.trans (ih (by omega))) (exp_pos a).le
    rw [← mul_assoc, ← exp_add,add_neg_cancel,exp_zero,one_mul,← mul_assoc,← exp_add] at he
    push_cast
    rwa [show a*(j+1:ℝ) = a+a*j by ring]

theorem survival_ratio {p : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ n < m, p n ≤ p (n+1) +
      ∑ j ∈ range (n+1), p (n-j) * (2*a * exp (-2 * (j+1:ℝ)))) :
    ∀ n < m, exp (-a) * p n ≤ p (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hb := survival_back (p := p) (n := n) (a := a) (fun i hi => ih i hi (hi.trans hn))
    have he : (∑ j ∈ range (n+1), p (n-j) * (2*a * exp (-2 * (j+1:ℝ)))) ≤ 2*a/3 * p n := by
      apply le_trans (b := ∑ j ∈ range (n+1), (a/3*p n)*(1/2:ℝ)^j)
      · refine sum_le_sum fun j hj => ?_
        apply (mul_le_mul_of_nonneg_right (hb j (Nat.le_of_lt_succ (mem_range.mp hj)))
          (by positivity : 0 ≤ 2*a*exp (-2 * (j+1:ℝ)))).trans
        have ht := mul_le_mul_of_nonneg_right (exp_half_cost ha' j)
          (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha) (hp n))
        linarith
      · rw [← Finset.mul_sum]
        have hg := hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
        have hc := hg.summable.sum_le_tsum (range (n+1)) (fun i _ => by positivity)
        rw [hg.tsum_eq] at hc
        exact (mul_le_mul_of_nonneg_left hc (mul_nonneg (by positivity : 0 ≤ a/3) (hp n))).trans_eq
          (by ring)
    linarith [hs n hn, mul_le_mul_of_nonneg_right (exp_survival ha ha') (hp n)]

theorem survival {p : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (h₀ : p 0 = 1)
    (hp : ∀ i, 0 ≤ p i)
    (hs : ∀ n < m, p n ≤ p (n+1) +
      ∑ j ∈ range (n+1), p (n-j) * (2*a * exp (-2 * (j+1:ℝ)))) :
    exp (-a*m) ≤ p m := by
  have hr := survival_ratio ha ha' hp hs
  have e : ∀ l ≤ m, exp (-a*l) ≤ p l := by
    intro l
    induction l with
    | zero => simp [h₀]
    | succ l ih =>
      intro hl
      rw [Nat.cast_succ,mul_add,mul_one,add_comm,exp_add]
      exact (mul_le_mul_of_nonneg_left (ih (by omega)) (exp_pos _).le).trans (hr l hl)
  exact e _ le_rfl

/-- Establishes simultaneous avoidance on every subinterval; all hazard events
refer to the same original box. -/
theorem avoidance {R : Hazards m} {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (hm : ∀ i j, i < j → j ≤ m → MeasurableSet (R i j))
    (hr : ∀ i j, i < j → j ≤ m → OnSites (sites m i j) (R i j))
    (hp : ∀ i j, i < j → j ≤ m → (Measure.pi μ).real (R i j) ≤
      2*a*exp (-2 * ((j-i:ℕ):ℝ))) :
    exp (-a*m) ≤ (Measure.pi μ).real (avoid R m) := by
  apply survival (p := fun l => (Measure.pi μ).real (avoid R l)) ha ha'
  · have e : avoid R 0 = Set.univ := by
      ext; simp only [avoid,Set.mem_ofPred_eq,Set.mem_univ,iff_true]; intros; omega
    rw [e,probReal_univ]
  · exact fun _ => measureReal_nonneg
  intro n hn
  apply (avoid_step (R := R) (n := n) (fun i j hi hj => hm i j hi (by omega))
    (fun i j hi hj => hr i j hi (by omega)) μ).trans
  refine add_le_add_right (sum_le_sum fun i hi => ?_) _
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  apply (hp (n-i) (n+1) (by omega) hn).trans_eq
  rw [show n+1-(n-i)=i+1 by have := mem_range.mp hi; omega,Nat.cast_succ]

end XXZ
