module

public import XXZ.PreparedSlot

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


theorem scaled_separation {W x w e e' : ℝ} (hw : 0 < W)
    (hw' : w ≤ x/4) (he : |e-e'-x| ≤ w/4) :
    W*x/2 ≤ W*e-W*e' ∧ |W*e-W*e'| ≤ 2*W*x ∧ |W*e-W*e'-W*x| ≤ (W*w/2)/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp he).1 hw.le
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp he).2 hw.le
  have h₃ := mul_le_mul_of_nonneg_left hw' hw.le
  simp only [abs_le]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [h₁,h₂,h₃]

theorem physical_strength {W t x e e' u v : ℝ} {p q d : ℕ} {f g : ℕ → ℝ}
    (hw : 0 < W) (ht : 0 < t) (hx : 0 < x)
    (he : W*x/2 ≤ W*e-W*e') (hu : 1/500 ≤ |mix u v e e'|)
    (hm : t*(1/2:ℝ)^d/3072 ≤ |moment p q 0 f g|) (a : ℕ) (J : ℝ) :
    t*x*(1/2:ℝ)^d/200000000 ≤
      |W*e-W*e'| * |mix (u/W) (v/W^2) (W*e) (W*e') *
        moment (a+p) (a+q) a (install J a f) (install J a g)| := by
  have hv : mix (u/W) (v/W^2) (W*e) (W*e') = mix u v e e' / W := by
    unfold mix
    field_simp
  rw [hv,install_moment,abs_mul,abs_div,abs_div,abs_of_pos hw,
    abs_of_pos (by norm_num : (0:ℝ)<64)]
  apply le_trans _ (mul_le_mul (he.trans (le_abs_self _))
    (mul_le_mul (div_le_div_of_nonneg_right hu hw.le)
      (div_le_div_of_nonneg_right hm (by norm_num)) (by positivity) (by positivity))
    (by positivity) (abs_nonneg _))
  have hp : 0 < t*x*(1/2:ℝ)^d := by positivity
  calc
    _ ≤ t*x*(1/2:ℝ)^d/196608000 := by gcongr; norm_num
    _ = _ := by field_simp; norm_num

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


variable {L a : ℕ} {h : ℕ → ℝ} {A : Set (Fields G.len)} {β y b τ P : ℝ}

def error (J Δ W : ℝ) := 28*coupling J Δ*G.depthError J Δ W

structure Adequate (J Δ W β x y b τ : ℝ) : Prop where
  left : hopping J W*x/256 ≤ hopping J W^G.d
  right : hopping J W^G.d ≤ x/256
  tails : hopping J W^(2*G.k) ≤ G.depthError J Δ W
  mass : b ≤ G.baseMass J Δ W β
  price : Tolerance (fee W β) (maxFactor J Δ W β) τ (G.error J Δ W) (2*W*x)
    (maxDensity J Δ W) y b G.m
  signal : 6*fee W β*y ≤ hopping J W*x*(1/2:ℝ)^G.d/200000000

theorem event_line (hs : Scales J Δ W) (hβ : 0 ≤ β) (hu : u^2+v^2=1)
    (hx : 0 < x) (hw : 0 < w) (hw' : w ≤ x/4)
    (hc : G.Adequate J Δ W β x y b τ) (hh : ∀ k, |h k| ≤ W)
    (hl : a+G.m ≤ L) (hr : G.Rotates J Δ W A)
    (he : window G.m a h ∈ G.event A J Δ W u v x w) :
    ∃ (X : Op L) (θ Q : ℝ), Line J Δ h β (u/W) (v/W^2) a G.m (W*x) (W*w/2) y b
      (2*G.error J Δ W) X θ Q 1 := by
  obtain ⟨P,hP⟩ := G.event_prepared hs.positive hl hr he
  obtain ⟨e,e',f,g,hf,hg,ht,hv,hm⟩ := he.2.2.2
  have hp := G.p_left
  have hq := G.q_right
  have hpq := G.pq
  have h₁ := install_beam J Δ hs.positive h a (by change G.q ≤ G.m; omega : G.frame.q ≤ G.m)
    hf hc.tails
  have h₂ := install_beam J Δ hs.positive h a (by change G.q ≤ G.m; omega : G.frame.q ≤ G.m)
    hg hc.tails
  have h₃ := hc.mass.trans (G.event_mass hs hl hh hβ he)
  obtain ⟨hd,ho,h₄⟩ := scaled_separation hs.positive hw' ht
  have hw₀ := hs.positive
  have hne : W*e ≠ W*e' := by linarith only [hd,mul_pos hw₀ hx]
  rw [G.sep] at hm
  exact line_of_beams hh hw₀ hβ hu G.size_min hl (by omega : a+3 ≤ a+G.p)
    (by omega : a+G.p < a+G.q) (by omega) hP h₃ h₁ h₂ hne (by positivity) h₄ ho hc.price
    (hc.signal.trans (physical_strength hw₀ hs.hop_pos hx hd hv hm a J))

theorem often (hs : Scales J Δ W) (hβ : 0 ≤ β) (hu : u^2+v^2=1)
    (hx : 0 < x) (hx' : x ≤ 1/10000) (hw : 0 < w) (hw' : w ≤ x/4)
    (hc : G.Adequate J Δ W β x y b τ) (hp : 2*P*G.m ≤ G.chance J Δ W w) :
    Often J Δ W β u v G.m (W*x) (W*w/2) y b (2*G.error J Δ W) P := by
  obtain ⟨A,hr,he,hm⟩ := G.frequent hs hu hx hx' hw hw' hc.left hc.right
  exact ⟨G.event A J Δ W u v x w,he,hp.trans hm,
    fun h hh a L hl => G.event_line hs hβ hu hx hw hw' hc hh hl hr⟩

end Layout

end Band

end XXZ
