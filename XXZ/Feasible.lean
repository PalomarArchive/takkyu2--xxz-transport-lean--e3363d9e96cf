module

public import XXZ.LeakCost

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {J Δ W β C D x w : ℝ} {k K : ℕ}

structure Large (J Δ W β C D : ℝ) (k : ℕ) : Prop where
  offset : exp 8 / coldFactor J Δ W β ≤ exp (k/100)
  prob : (32000*32*exp 9) * (k:ℝ)^2 ≤ exp (k/100)
  strength : 1200000000*fee W β / hopping J W ≤ exp (k/100)
  quiet : 4*fee W β*(28*coupling J Δ) ≤ exp (k/100)
  error : 28*coupling J Δ ≤ exp (k/100)
  noise : (noiseConst J Δ W β * 32^2) * (k:ℝ)^2 ≤ exp (k/100)
  leakage : leakFactor J Δ W C D ≤ exp (k/100)

theorem large_exists (J Δ W β C D : ℝ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k ≥ K, Large J Δ W β C D k := by
  have hf : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ Large J Δ W β C D k := by
    filter_upwards [eventually_ge_atTop 1,eventually_constant (exp 8 / coldFactor J Δ W β),
      eventually_expense (32000*32*exp 9),eventually_constant (1200000000*fee W β / hopping J W),
      eventually_constant (4*fee W β*(28*coupling J Δ)),eventually_constant (28*coupling J Δ),
      eventually_expense (noiseConst J Δ W β * 32^2),eventually_constant (leakFactor J Δ W C D)]
      with k hk h₁ h₂ h₃ h₄ h₅ h₆ h₇
    exact ⟨hk,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩
  obtain ⟨K,hK⟩ := eventually_atTop.1 hf
  exact ⟨K,(hK K le_rfl).1,fun k hk => (hK k hk).2⟩

structure Fits (J Δ W β C D x w : ℝ) (K : ℕ) (G : Layout) : Prop where
  short : (G.k:ℝ) ≤ -log w / disorderLog J Δ W + (K+1:ℝ)
  price : G.Adequate J Δ W β x (signalScale x G.k) (massScale G.k) (scaleRoot J Δ W G.k)
  prob : 2*freqScale w G.k*G.m ≤ G.chance J Δ W w
  leakage : 16 * (C*x^damping) * (20/(W*w/2)^2 * (D * (2*G.error J Δ W)^2)) ≤
      signalScale x G.k ^ 2 * massScale G.k ^ 2 * freqScale w G.k

theorem choose_slot (hs : Scales J Δ W) (hβ : 0 ≤ β)
    (hC : 0 < C) (hD : 0 < D) (hK : 1 ≤ K) (hc : ∀ k ≥ K, Large J Δ W β C D k)
    (hx : 0 < x) (hx' : x ≤ 1) (ht : x < hopping J W^7)
    (hw : 0 < w) (hw' : w ≤ x/4) :
    ∃ G : Layout, Fits J Δ W β C D x w K G := by
  obtain ⟨k,hk,hr,he⟩ := exponential_size hs.log_lower hK hw (by linarith)
  have hb : hopping J W ^ k ≤ x/256 := by
    apply (pow_le_pow_left₀ hs.hop_pos.le hs.hop_le _).trans
    rw [← exp_nat_mul,mul_comm]
    exact he.trans (by linarith only [hw'])
  obtain ⟨d,hd,hd',h₁,h₂⟩ := distance_choice hs.hop_pos (by linarith only [hs.hop_max])
    hx ht hb
  let G : Layout := ⟨k,d,hK.trans hk,hd⟩
  have ha := hc k hk
  have hm : Tolerance (fee W β) (maxFactor J Δ W β) (scaleRoot J Δ W G.k)
      (G.error J Δ W) (2*W*x) (maxDensity J Δ W) (signalScale x G.k) (massScale G.k) G.m :=
    ⟨fee_one W hβ,exp_pos _,mul_pos hx (exp_pos _),(exp_pos _).le,
      G.error_fit hs ha.error,G.tiny_fit hs ha.quiet,G.quiet_fit hs,
      G.noise_fit hs hβ hx hx' he hw' hd' ha.noise⟩
  exact ⟨G,hr,⟨h₁,h₂,G.tails_fit hs,G.mass_fit hs hβ hd' ha.offset,
    hm,G.signal_fit hs hx hd' ha.strength⟩,G.chance_fit hs hw hd' ha.prob,
    G.leakage_fit hs hC hD hx hw hw' he ha.leakage⟩

end Band

end XXZ
