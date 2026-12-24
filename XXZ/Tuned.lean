module

public import XXZ.Signal

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {L a m p q : ℕ} {J Δ β W u v τ ε R Ω b μ x w y d δ D : ℝ}
    {r s : ℝ} {h f g : ℕ → ℝ} {A B P : Op L}

structure Tolerance (R M τ ε Ω D y b : ℝ) (m : ℕ) : Prop where
  price : 1 ≤ R
  positive : 0 < b
  factor : 0 < y
  quiet : 0 ≤ τ
  small : ε ≤ b
  tiny : 4*R*ε ≤ τ^2
  compact : τ ≤ b
  reliable : noise R M τ ε Ω D m ≤ 3*R*y*b

theorem line_of_modes (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β) (hm : 3 ≤ m)
    (hl : a+m ≤ L) (hw : 0 < w) (hr : |r-s-x| ≤ w/2) (hu : |r-s| ≤ Ω)
    (ht : Tolerance R (maxFactor J Δ W β) τ ε Ω D y b m)
    (hd : magnitude J Δ W u v ≤ D)
    (ha : Mode J Δ h β R μ ε r (inset a m) A)
    (hb : Mode J Δ h β R μ ε s (inset a m) B) (ho : Aᵀ*B = 0)
    (he : avg J Δ h β (Aᵀ*panel L J Δ h u v a a (a+m)*B) = d*μ)
    (hc : 6*R*y ≤ |r-s| * |d|) (hb' : b ≤ μ) :
    ∃ (X : Op L) (θ Q : ℝ), Line J Δ h β u v a m x w y b (2*ε) X θ Q 1 := by
  have hε := (norm_nonneg _).trans ha.residual
  have hμ := (ht.positive.trans_le hb').le
  have hR := zero_le_one.trans ht.price
  have hy := ht.factor.le
  have hΩ := (abs_nonneg _).trans hu
  have hτ := ht.quiet
  have hloss := loss_nonneg (maxFactor_one J Δ ((abs_nonneg _).trans (hh 0)) hβ)
  have hq : b ≤ 3*R*μ :=
    hb'.trans (le_mul_of_one_le_left hμ (by linarith only [ht.price]))
  have ht' : 4*R*ε ≤ (3*R*μ)^2 :=
    ht.tiny.trans (pow_le_pow_left₀ hτ (ht.compact.trans hq) _)
  have hquiet := transition_quiet ha hb hβ (by rw [ho,norm_zero]; exact hε) ht'
  have hsig := signal_estimate hh hβ hm hl hτ ht.tiny hu ha hb ho he
  rw [abs_mul,abs_of_nonneg hμ,← mul_assoc] at hsig
  have hn : noise R (maxFactor J Δ W β) τ ε Ω (magnitude J Δ W u v) m ≤ 3*R*y*μ := by
    apply le_trans _ (ht.reliable.trans (mul_le_mul_of_nonneg_left hb' (by positivity)))
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  have hv := transition_variance ha hb hβ (ht.small.trans hb')
  obtain ⟨X,θ,hx⟩ := orient (u := u) (v := v) (a := a) (m := m) (y := y) hw hr
    ((ha.loc.mul hb.loc.transpose).mono inset_sub) (one_prod ha.small (one_t hb.small)) hq hv
    (fun S hs => hquiet S (Disjoint.mono_left inset_sub hs)) (transition_defect ha hb)
    (by linarith only [hsig,hn,mul_le_mul_of_nonneg_right hc hμ])
  exact ⟨X,θ,_,hx⟩

def maxDensity (J Δ W : ℝ) := 1/W*(1/2) + 1/W^2 * strength J Δ W

theorem scaled_magnitude (J Δ : ℝ) (hw : 0 < W) (hu : u^2+v^2=1) :
    magnitude J Δ W (u/W) (v/W^2) ≤ maxDensity J Δ W := by
  rw [magnitude,maxDensity,abs_div,abs_div,abs_of_pos hw,abs_of_pos (sq_pos_of_pos hw)]
  exact add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (unit_abs hu).1 hw.le) (by norm_num))
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (unit_abs hu).2 (sq_nonneg W)) (strength_nonneg J Δ hw.le))

theorem maxDensity_pos (J Δ : ℝ) (hw : 0 < W) : 0 < maxDensity J Δ W :=
  add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg (by positivity) (strength_nonneg J Δ hw.le))

theorem line_of_beams (hh : ∀ k, |h k| ≤ W) (hw : 0 < W) (hβ : 0 ≤ β) (hu : u^2+v^2=1)
    (hm : 3 ≤ m) (hl : a+m ≤ L) (hp : a+3 ≤ p) (hq : p < q) (hq' : q+3 ≤ a+m)
    (hx : Prepared J Δ h (a+1) (a+m-1) (p-2) (q+2) ε P)
    (hμ : b ≤ avg J Δ h β (vac L (inset a m)))
    (hf : Beam J Δ W h p q ε r f) (hg : Beam J Δ W h p q ε s g)
    (hne : r ≠ s) (hw' : 0 < w) (hr : |r-s-W*x| ≤ w/2) (ho : |r-s| ≤ Ω)
    (ht : Tolerance (fee W β) (maxFactor J Δ W β) τ (28*coupling J Δ*ε) Ω
      (maxDensity J Δ W) y b m)
    (hc : 6*fee W β*y ≤ |r-s| * |mix (u/W) (v/W^2) r s * moment p q a f g|) :
    ∃ (X : Op L) (θ Q : ℝ), Line J Δ h β (u/W) (v/W^2) a m (W*x) w y b
      (2*(28*coupling J Δ*ε)) X θ Q 1 := by
  have hs : collar p q ⊆ Set.Ico (a+1) (a+m-1) :=
    Set.Ico_subset_Ico (by omega) (by omega)
  have hf' := beam_mode hβ (by omega) hq (by omega : q+2 ≤ L) hs hx hf
  have hg' := beam_mode hβ (by omega) hq (by omega : q+2 ≤ L) hs hx hg
  exact line_of_modes hh hβ hm hl hw' hr ho ht (scaled_magnitude J Δ hw hu) hf' hg'
    (create_orthogonal (by omega) hq (by omega) hf.toWave hg.toWave hne P)
    (create_panel _ _ _ (by omega) (by omega) hq (by omega) hf.toWave hg.toWave hne β P) hc
    (hμ.trans (seed_floor J Δ h β hs hx.keeps hx.symm))

end Band

end XXZ
