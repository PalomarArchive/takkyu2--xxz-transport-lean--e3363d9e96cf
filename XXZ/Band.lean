module

public import XXZ.Physical

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-!
Approximate local transitions need not share the exact same frequency.
The variance of their sum outside a common window contracts under
multiplication of each coefficient by its own normalized detuning.
Only matrix entries off the diagonal are needed against an open-chain current.
-/

namespace Band

variable {L : ℕ} (E : Config L → ℝ) (β : ℝ) (U : Op L)

def outside (f : ℝ → ℝ) (X : Op L) : ℝ :=
  ∑ i, ∑ j, (gibbs E β i + gibbs E β j)/2 *
    (if i = j then 0 else (1 - f (E i - E j)) * rotate U X i j ^ 2)

theorem outside_le {f : ℝ → ℝ} (hf : ∀ e, 0 ≤ f e) (X : Op L) :
    outside E β U f X ≤ variance E β U X := by
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  split_ifs
  · exact sq_nonneg _
  rw [sub_zero]
  exact mul_le_of_le_one_left (sq_nonneg _) (sub_le_self _ (hf _))

theorem scalar_step {w e x r y z a : ℝ} (hw : 0 < w)
    (he : w ≤ |e - x|) (h : (e - x)*y = r + w/2*z)
    (ha : 0 ≤ a) (hb : a ≤ 1) :
    a * y^2 ≤ 2 / w^2 * r^2 + (1/2) * (a * z^2) := by
  have h₁ := mul_le_mul_of_nonneg_right (sq_le_sq.mpr
    (by rwa [abs_of_pos hw] : |w| ≤ |e-x|)) (sq_nonneg y)
  rw [← mul_pow (e-x), h] at h₁
  have h₂ : w^2 * y^2 ≤ 2 * r^2 + w^2 / 2 * z^2 := by
    linarith only [h₁,sq_nonneg (r-w/2*z)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₂ ha,
    mul_le_mul_of_nonneg_right hb (sq_nonneg r)]

theorem outside_step {w x : ℝ} {f : ℝ → ℝ} (hw : 0 < w)
    (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1) (hi : ∀ e, |e-x| < w → f e = 1)
    {Y Z R : Op L}
    (h : ∀ i j, (E i - E j - x) * rotate U Y i j =
      rotate U R i j + w/2 * rotate U Z i j) :
    outside E β U f Y ≤ 2 / w^2 * variance E β U R + (1/2) * outside E β U f Z := by
  unfold outside variance
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_left_comm, mul_left_comm (1/2 : ℝ), ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  by_cases e : i = j
  · simp only [e,ite_true,mul_zero,add_zero]
    positivity
  simp only [e,ite_false,sub_zero]
  rcases lt_or_ge |E i-E j-x| w with hl|hl
  · rw [hi _ hl,sub_self,zero_mul,zero_mul,mul_zero,add_zero]
    positivity
  exact scalar_step hw hl (h i j) (sub_nonneg.mpr (hf _).2) (sub_le_self _ (hf _).1)

def blend (n : ℕ) (X : ℕ → Op L) (c : ℕ → ℝ) : Op L :=
  ∑ i ∈ range n, c i • X i

def Small (c : ℕ → ℝ) := ∀ i, |c i| ≤ 1

variable (J Δ : ℝ) (h : ℕ → ℝ)

theorem contraction {w x B D : ℝ} {f : ℝ → ℝ} (hw : 0 < w)
    (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1) (hi : ∀ e, |e-x| < w → f e = 1)
    (n : ℕ) (X : ℕ → Op L) (θ : ℕ → ℝ) (ht : Small θ)
    (hX : ∀ c, Small c →
      variance (energies L J Δ h) β (basis L J Δ h) (blend n X c) ≤ B)
    (hR : ∀ c, Small c →
      variance (energies L J Δ h) β (basis L J Δ h)
        (blend n (fun k => liouv (H L J Δ h) (X k) - (x+w/2*θ k) • X k) c) ≤ D)
    (c : ℕ → ℝ) (hc : Small c) :
    outside (energies L J Δ h) β (basis L J Δ h) f (blend n X c) ≤ 4 / w^2 * D := by
  let g := fun d => outside (energies L J Δ h) β (basis L J Δ h) f (blend n X d)
  let s := g '' {d | Small d}
  have hb : BddAbove s := by
    refine ⟨B,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    exact (outside_le _ _ _ (fun e => (hf e).1) _).trans (hX _ hd)
  have hm (d) (hd : Small d) : g d ≤ sSup s := le_csSup hb ⟨d,hd,rfl⟩
  have he : sSup s ≤ 2/w^2*D + (1/2)*sSup s := by
    apply csSup_le (show s.Nonempty from ⟨_,c,hc,rfl⟩)
    rintro _ ⟨d,hd,rfl⟩
    have ht' : Small (d*θ) := fun i => by
      rw [Pi.mul_apply,abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (ht i)).trans (hd i)
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (hR _ hd) (by positivity : 0 ≤ 2/w^2))
      (mul_le_mul_of_nonneg_left (hm _ ht') (by norm_num : 0 ≤ (1/2:ℝ))))
    apply outside_step _ _ _ hw hf hi
    intro i j
    simp only [blend,rotate_sum,Matrix.sum_apply,rotate_smul,Matrix.smul_apply,
      smul_eq_mul,rotate_sub, Matrix.sub_apply, rotate_liouv,Pi.mul_apply,Finset.mul_sum,
      ← sum_add_distrib]
    apply sum_congr rfl
    intro k _
    ring
  change g c ≤ _
  simp only [div_eq_mul_inv] at he ⊢
  linarith only [hm c hc,he]

theorem scalar_young {b f : ℝ} (hb : 0 < b) (hf : f ∈ Set.Icc (0:ℝ) 1) (a y z : ℝ) :
    2*a*(y*z) ≤ a^2*y^2 + z^2*f + b*z^2 + a^2/b * ((1-f)*y^2) := by
  have h₁ := mul_nonneg hf.1 (sq_nonneg (a*y-z))
  have h₂ := mul_nonneg (div_nonneg (sub_nonneg.mpr hf.2) hb.le) (sq_nonneg (a*y-b*z))
  rw [div_eq_mul_inv] at h₂ ⊢
  have he := mul_inv_cancel₀ hb.ne'
  linear_combination h₁ + h₂ + mul_nonneg (sub_nonneg.mpr hf.2) (sq_nonneg (a*y)) +
    mul_nonneg (mul_nonneg hf.1 hb.le) (sq_nonneg z) +
    ((1-f)*(b*z^2-2*a*y*z))*he

theorem test {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b) (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1)
    (hu : U * Uᵀ = 1) (hL : 0 < L) (Y A : Op L) (hz : ∀ i, rotate U A i i = 0) (a : ℝ) :
    2*a*covariance E β U Y A ≤ a^2*variance E β U Y +
      L * (∫ e, f e ∂lines L E β U A) + b*variance E β U A + a^2/b * outside E β U f Y := by
  have he : mean E β U A = 0 := by simp [mean,hz]
  rw [mixed_trace β E U Y A hu he,lines_integral,mul_div_cancel₀ _
    (by exact_mod_cast hL.ne' : (L:ℝ) ≠ 0)]
  unfold variance outside
  simp only [he, ite_self, sub_zero, Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  rw [mul_left_comm (2*a),mul_left_comm (a^2),mul_left_comm b,mul_left_comm (a^2/b),
    ← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by
    have := gibbs_pos E β i
    have := gibbs_pos E β j
    positivity)
  by_cases e : i = j
  · simp only [e,ite_true,hz,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,add_zero]
    positivity
  simp only [e,ite_false,sub_zero]
  exact scalar_young hb (hf _) a _ _

theorem current_test {b : ℝ} {f : ℝ → ℝ} (hb : 0 < b)
    (hf : ∀ e, f e ∈ Set.Icc (0:ℝ) 1) (hL : 0 < L) (Y : Op L) (u v a : ℝ) :
    let E := energies L J Δ h
    let U := basis L J Δ h
    let A := total (H L J Δ h) (density L J Δ h u v)
    2*a*covariance E β U Y A ≤ a^2*variance E β U Y +
      L * (∫ e, f e ∂spectrum J Δ h β u v L) + b*variance E β U A +
        a^2/b * outside E β U f Y := by
  apply test _ _ _ hb hf (basis_right _ _ _) hL
  intro i
  rw [total_liouv,rotate_liouv,sub_self,zero_mul]

end Band

end XXZ
