module

public import XXZ.Allowance

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real Atom

variable {m k : ℕ} {lam r s δ A B : ℝ} {us vs : List (Atom m)}

theorem Atom.Small.iterate_brackets (hu : Small lam s A us) (hv : Small lam s B vs)
    (hd : 0 < δ) (n : ℕ) (hr : 0 ≤ r) (hs : r+n*δ ≤ s) :
    Small lam r ((8*(1+δ⁻¹)*A)^n * B) (iterated us n vs) := by
  induction n generalizing r with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero] at hs
    rw [pow_zero,one_mul]
    exact hv.lower hs
  | succ n ih =>
    rw [Nat.cast_succ] at hs
    rw [iterated,Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (hu.lower (show r+δ ≤ s by nlinarith)).brackets
      (ih (add_nonneg hr hd.le) (by linarith)) hr hd le_rfl

theorem next_le_middle (k : ℕ) : reserve (k+1) ≤ middle k := by
  have := wave_pos k
  rw [← middle_next]
  exact le_add_of_nonneg_right (by positivity)

theorem middle_le_reserve (k : ℕ) : middle k ≤ reserve k :=
  (le_add_of_nonneg_right (quarter_pos k).le).trans
    ((le_add_of_nonneg_right (quarter_pos k).le).trans (middle_reserve _).le)

theorem Stage.iteration_mass (S : Stage m lam k) {n : ℕ} (hn : 1 ≤ n) :
    Small lam (reserve (k+1)) ((24*wave k*n*generatorBound lam k)^n * innerBound lam k)
      (iterated S.generator n (S.inner n)) := by
  have hw := wave_pos k
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  let d := 1/(2*wave k*n)
  have hd : 0 < d := by unfold d; positivity
  have hs : reserve (k+1)+n*d ≤ middle k := by
    rw [← middle_next]
    apply le_of_eq
    congr 1
    unfold d
    field_simp
  have hc : 8*(1+d⁻¹) ≤ 24*wave k*n := by
    unfold d
    rw [one_div,inv_inv]
    nlinarith [wave_one k]
  exact (S.generator_mass.iterate_brackets ((S.inner_mass n).lower (middle_le_reserve _))
    hd n (reserve_pos _).le hs).mono (mul_le_mul_of_nonneg_right
     (pow_le_pow_left₀ (by have := generatorBound_pos lam k; positivity)
       (mul_le_mul_of_nonneg_right hc (generatorBound_pos _ _).le) n) (innerBound_pos _ _).le)

def debit (lam : ℝ) (k t : ℕ) :=
  exp (-lam*(3*((t:ℝ)-1)+2/5*t)*wave k)

theorem Atom.done_point (k t : ℕ) (u : Atom m) (lam r : ℝ) (i : ℕ) :
    point lam r i (u.done k t) = debit lam k t * point lam r i u := by
  have he : weigh lam r (u.done k t) = debit lam k t * weigh lam r u := by
    simp only [weigh,done,finish,debit,← mul_assoc,← exp_add]
    congr 2
    ring
  rw [point,point,he,mul_ite,mul_zero]
  rfl

theorem Atom.Small.finish (h : Small lam r A us) (k t : ℕ) :
    Small lam r (debit lam k t * A) (us.map fun u => u.done k t) :=
  h.map_le _ (exp_pos _).le (fun i u => (done_point k t u _ _ i).le)

def margin (lam : ℝ) (k : ℕ) := exp (-20*wave k)*exp (-lam)

theorem margin_pos (lam : ℝ) (k : ℕ) : 0 < margin lam k :=
  mul_pos (exp_pos _) (exp_pos _)

/-- Records the exponential weight saving gained from promoting at least one input. -/
theorem first_debit (hl : 64 ≤ lam) (k : ℕ) :
    debit lam k 1 * innerBound lam k ≤ margin lam k := by
  rw [debit,innerBound,margin,← mul_assoc,← exp_add,Nat.cast_one]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [wave_one k])) (exp_pos _).le

theorem Stage.slow_mass (S : Stage m lam k) :
    Small lam (reserve (k+1)) (margin lam k) S.slow := by
  have hs : Small lam (reserve k) (innerBound lam k) (S.candidates.map (dark lam k S.ds)) := by
    apply (S.candidate_mass.dark _ _).mono
    rw [innerBound,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [inner_const k]) (exp_pos _).le
  have h := ((hs.finish k 1).mono (first_debit S.large k)).lower
    ((next_le_middle k).trans (middle_le_reserve k))
  rw [List.map_map] at h
  exact h.reflect abs_one

def furtherDebit (lam : ℝ) (k : ℕ) := exp (-lam*(3+2/5)*wave k)

theorem debit_split (lam : ℝ) (k n : ℕ) :
    debit lam k (n+1) = debit lam k 1 * furtherDebit lam k ^ n := by
  rw [debit,debit,furtherDebit,← exp_nat_mul,← exp_add,Nat.cast_succ,Nat.cast_one]
  congr 1
  ring

theorem further_cost (hl : 64 ≤ lam) (k : ℕ) :
    furtherDebit lam k * (24*wave k*generatorBound lam k) * exp 1 ≤ 1/2 := by
  have hw := wave_pos k
  have he : 24 ≤ exp 4 := by
    have h := exp_integer (n := 4)
    norm_num at h
    exact le_trans (by norm_num) h
  have hb : 24*wave k ≤ exp (4+wave k) := by
    rw [exp_add]
    exact mul_le_mul he (by linarith [add_one_le_exp (wave k)]) hw.le (exp_pos _).le
  apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hb (generatorBound_pos lam k).le)
      (by unfold furtherDebit; positivity : 0 ≤ furtherDebit lam k)) (exp_pos _).le)
  apply le_trans _ (show exp (-1) ≤ 1/2 by
    rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_floor_one])
  unfold furtherDebit generatorBound gain
  rw [← exp_nat_mul]
  simp only [← exp_add]
  apply exp_le_exp.mpr
  push_cast
  nlinarith

theorem factorial_cost (n : ℕ) :
    (n.factorial:ℝ)⁻¹ * (n:ℝ)^n ≤ exp 1 ^ n := by
  rw [mul_comm,← div_eq_mul_inv,← exp_nat_mul,mul_one]
  exact pow_div_factorial_le_exp _ (Nat.cast_nonneg _) n

theorem promotion_cost (hl : 64 ≤ lam) (k n : ℕ) :
    debit lam k (n+1) * (|(n.factorial:ℝ)⁻¹| *
      ((24*wave k*n*generatorBound lam k)^n * innerBound lam k)) ≤
      margin lam k * (1/2)^n := by
  rw [abs_of_nonneg (by positivity),debit_split]
  have hd := show 0 < furtherDebit lam k from exp_pos _
  have hf := show 0 < debit lam k 1 from exp_pos _
  have hg := generatorBound_pos lam k
  have hw := wave_pos k
  have hi := innerBound_pos lam k
  apply le_trans _ (mul_le_mul (first_debit hl k)
    (pow_le_pow_left₀ (by positivity) (further_cost hl k) n) (by positivity) (margin_pos _ _).le)
  rw [mul_pow (furtherDebit _ _ * _) (exp 1)]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (factorial_cost n) (by positivity)) (by positivity))
  simp only [mul_pow]
  exact le_of_eq (by ring)

theorem Stage.homogeneous_mass (S : Stage m lam k) {n : ℕ} (hn : 1 ≤ n) :
    Small lam (reserve (k+1)) (margin lam k*(1/2)^n) (S.homogeneous n) := by
  have h := (((S.iteration_mass hn).scale (n.factorial:ℝ)⁻¹).finish k (n+1)).mono
    (promotion_cost S.large k n)
  rw [List.map_map] at h
  exact h

theorem Stage.proposal_mass (S : Stage m lam k) (N : ℕ) :
    Small lam (reserve (k+1)) (2*margin lam k) (S.proposals N) := by
  have h (n : ℕ) : Small lam (reserve (k+1)) (margin lam k*(2-(1/2)^n)) (S.proposals n) := by
    induction n with
    | zero => simpa [proposals,show (2:ℝ)-1=1 by norm_num] using S.slow_mass
    | succ n ih =>
      rw [S.proposals_succ]
      exact (ih.append (S.homogeneous_mass (Nat.succ_pos n))).mono
        (by rw [pow_succ]; exact le_of_eq (by ring))
  exact (h N).mono (by nlinarith [margin_pos lam k,show (0:ℝ) < (1/2)^N by positivity])

end XXZ
