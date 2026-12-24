module

public import XXZ.Disorder

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-!
Computes ordinary averages over all starting positions by splitting into
disjoint residue classes of a fixed word length, treating only non-overlapping
windows as independent without invoking relations between overlapping windows.
-/

theorem sum_rows {G : Type} [AddCommMonoid G] (f : ℕ → G) (n m : ℕ) :
    ∑ k ∈ range (n*m), f k = ∑ i ∈ range n, ∑ j ∈ range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

def avgUp (f : ℕ → ℝ) := fun n : ℕ => (∑ i ∈ range n, f i) / n

theorem div_infty {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => n / m) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (j*m)] with n hn
  exact (Nat.le_div_iff_mul_le hm).mpr hn

theorem mul_infty {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => n * m) atTop atTop := by
  exact tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_right n hm) tendsto_id

theorem ratio_floor {m : ℕ} (hm : 0 < m) :
    Tendsto (fun n : ℕ => ((n / m : ℕ) : ℝ) * m / n) atTop (𝓝 1) := by
  have t : Tendsto (fun n : ℕ => (m:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht := tendsto_const_nhds (x := (1:ℝ)) |>.sub t
  rw [sub_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have e : n < (n/m+1)*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    have e' : (n:ℝ) < (((n/m:ℕ):ℝ)+1)*m := by exact_mod_cast e
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (div_le_one (by exact_mod_cast hn : (0:ℝ) < n)).mpr
      (by exact_mod_cast Nat.div_mul_le_self n m)

theorem all_residues {f : ℕ → ℝ} {c : ℝ} {m : ℕ} (hm : 0 < m)
    (hf : ∀ i, 0 ≤ f i)
    (ha : ∀ j, Tendsto (avgUp (fun k => f (k*m+j))) atTop (𝓝 c)) :
    Tendsto (avgUp f) atTop (𝓝 c) := by
  have tl : Tendsto (fun n => avgUp f (n*m)) atTop (𝓝 c) := by
    have h := (tendsto_finsetSum (range m)
      (f := fun j => avgUp (fun k => f (k*m+j))) (a := fun _ => c)
      (fun j _ => ha j)).div_const (m:ℝ)
    have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_cancel_left₀ _ hm'] at h
    apply h.congr
    intro n
    simp only [avgUp, sum_rows, Nat.cast_mul]
    rw [sum_comm (s := range n), ← Finset.sum_div]
    ring
  have t0 := div_infty hm
  have t1 : Tendsto (fun n : ℕ => n / m + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ _) t0
  have hu : Tendsto (fun n : ℕ => (((n/m:ℕ):ℝ)+1) * m / n) atTop (𝓝 1) := by
    have h := (ratio_floor hm).add (tendsto_const_nhds.div_atTop
      (a := (m:ℝ)) (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h
    exact h.congr (fun n => by ring)
  have hlo := (tl.comp t0).mul (ratio_floor hm)
  have hhi := (tl.comp t1).mul hu
  rw [mul_one] at hlo hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop m] with n hn
    have hdiv : 0 < n/m := Nat.div_pos hn hm
    simp only [avgUp, Function.comp_apply, Nat.cast_mul]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : ((n/m:ℕ):ℝ) * m ≠ 0)]
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.div_mul_le_self n m)) fun i _ _ => hf i)
      (Nat.cast_nonneg n)
  · filter_upwards with n
    have htop : n ≤ (n/m+1)*m := ((Nat.div_lt_iff_lt_mul hm).mp (by omega)).le
    simp only [avgUp, Function.comp_apply, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [← mul_div_assoc, div_mul_cancel₀ _ (by positivity : (((n/m:ℕ):ℝ)+1) * m ≠ 0)]
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (range_mono htop) fun i _ _ => hf i)
      (Nat.cast_nonneg n)

section Words

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

def copies (μ : Measure X) : Measure (ℕ → X) := Measure.infinitePi fun _ : ℕ => μ

instance copies_prob : IsProbabilityMeasure (copies μ) := by unfold copies; infer_instance

theorem words_map (m x : ℕ) :
    (copies μ).map (fun h : ℕ → X => fun n : ℕ => fun i : Fin m => h (n*m+x+i)) =
    copies (Measure.pi fun _ : Fin m => μ) := by
  let index : ℕ × Fin m → ℕ := fun p => p.1 * m + x + p.2
  have hi : Function.Injective index := by
    rintro ⟨i,a⟩ ⟨j,b⟩ he
    change i*m+x+a.val = j*m+x+b.val at he
    have hij : i = j := by
      rcases lt_trichotomy i j with h | h | h
      · have := Nat.mul_le_mul_right m h
        rw [Nat.succ_mul] at this
        omega
      · exact h
      · have := Nat.mul_le_mul_right m h
        rw [Nat.succ_mul] at this
        omega
    subst j
    have : a = b := Fin.ext (Nat.add_left_cancel he)
    simp [this]
  change (copies μ).map ((MeasurableEquiv.curry ℕ (Fin m) X) ∘
    (fun h p => h (index p))) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop), copies,
    Measure.map_infinitePi_infinitePi_of_inj hi,
    Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin m) => μ)]
  simp only [Measure.infinitePi_eq_pi, copies]

theorem sliding {m : ℕ} (hm : 0 < m) (f : (Fin m → X) → ℝ)
    (hf : Measurable f) (hi : Integrable f (Measure.pi fun _ : Fin m => μ))
    (hp : ∀ x, 0 ≤ f x) :
    ∀ᵐ h ∂copies μ, Tendsto (avgUp (fun n => f (fun j => h (n+j)))) atTop
      (𝓝 (∫ z, f z ∂(Measure.pi fun _ : Fin m => μ))) := by
  have ha (x : ℕ) : ∀ᵐ h ∂copies μ,
      Tendsto (avgUp (fun n => f (fun j => h (n*m+x+j)))) atTop
        (𝓝 (∫ z, f z ∂(Measure.pi fun _ : Fin m => μ))) := by
    have hh := iid_strong (Measure.pi fun _ : Fin m => μ) f hf hi
    change ∀ᵐ h ∂copies (Measure.pi fun _ : Fin m => μ), _ at hh
    rw [← words_map μ m x] at hh
    have H := ae_of_ae_map (Measurable.aemeasurable (Measurable.of_eval fun _ =>
      Measurable.of_eval fun _ => measurable_pi_apply _)) hh
    unfold avgUp
    simpa only [smul_eq_mul, div_eq_inv_mul] using H
  filter_upwards [ae_all_iff.mpr ha] with h hh
  exact all_residues hm (fun _ => hp _) hh

end Words

end XXZ
