module

public import XXZ.Resample

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


def hopping (J W : ℝ) := |J|/(2*W)

structure Scales (J Δ W : ℝ) : Prop where
  interacting : J*Δ ≠ 0
  strong : coupling J Δ * exp 4096 ≤ W
  positive : 0 < W
  small : 4*coupling J Δ ≤ W
  high : 4*coupling J Δ ≤ W/20
  hop_pos : 0 < hopping J W
  hop_max : hopping J W ≤ 1/100000000
  delta : |Δ/W| ≤ 1/1000000

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


def Rotates (J Δ W : ℝ) (A : Set (Fields G.len)) : Prop :=
  ∀ y ∈ A, ∃ U : Op G.len, BoxRotation (decay J Δ W) (boxH (J/W) (Δ/W) y) U

def chance (J Δ W w : ℝ) :=
  w/16000 * (19/40:ℝ)^G.m * (exp (-cost J Δ W*G.len))^2

theorem chance_pos (J Δ W : ℝ) (hw : 0 < w) : 0 < G.chance J Δ W w := by
  unfold chance
  positivity

theorem normalized_guards (hs : Scales J Δ W) :
    ∃ A : Set (Fields G.len), MeasurableSet A ∧
      exp (-cost J Δ W*G.len) ≤ (Measure.pi (fun _ : Fin G.len => conditioned W)).real A ∧
      G.Rotates J Δ W A := by
  obtain ⟨hg,hp,_,_,hd⟩ := strong_parameters hs.interacting hs.strong
  let _ := conditioned_prob hp
  have hl : 64 ≤ log (W/coupling J Δ)/64 := by unfold decay at hd; linarith
  exact strong_box G.len_pos hl (normal_small hg hp) (fun _ : Fin G.len => conditioned W)
    (fun _ => conditioned_thin hp)

theorem two_guards (hs : Scales J Δ W) {A : Set (Fields G.len)}
    (hA : MeasurableSet A)
    (ha : exp (-cost J Δ W*G.len) ≤ (Measure.pi (fun _ : Fin G.len => conditioned W)).real A) :
    (19/40:ℝ)^G.m * (exp (-cost J Δ W*G.len))^2 ≤
      (Measure.pi (fun _ : Fin G.m => dividedLaw W)).real (allHigh G.m ∩ G.both A) := by
  let _ := conditioned_prob hs.positive
  rw [high_probability hs.positive,G.both_probability _ hA]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le ha _) (by positivity)

def event (A : Set (Fields G.len)) (J Δ W u v x w : ℝ) : Set (Fields G.m) :=
  divided W ⁻¹' G.success A (hopping J W) (Δ/W) u v x w

theorem frequent (hs : Scales J Δ W) (hu : u^2+v^2=1)
    (hx : 0 < x) (hx' : x ≤ 1/10000) (hw : 0 < w) (hw' : w ≤ x/4)
    (hd : hopping J W*x/256 ≤ hopping J W^G.d) (hd' : hopping J W^G.d ≤ x/256) :
    ∃ A : Set (Fields G.len), G.Rotates J Δ W A ∧
      MeasurableSet (G.event A J Δ W u v x w) ∧
      G.chance J Δ W w ≤ (boxLaw W G.m).real (G.event A J Δ W u v x w) := by
  obtain ⟨A,hA,ha,hr⟩ := G.normalized_guards hs
  obtain ⟨c,hc⟩ := target_level hu
  have h₁ := G.first_field hs.positive hA hc
  have h₂ := G.second_field hs.positive hA hs.hop_pos hs.hop_max hs.delta hx hx' hw hw'
    hu hc hd hd'
  have he := G.success_measurable (t := hopping J W) (η := Δ/W) (u := u) (v := v) (x := x)
    (w := w) hA
  refine ⟨A,hr,he.preimage (divided_measurable W),?_⟩
  rw [Measure.real_def,event,← Measure.map_apply (divided_measurable W) he,divided_pi hs.positive]
  apply le_trans _ h₂
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (G.two_guards hs hA ha) (by norm_num : (0:ℝ) ≤ 1/1000)).trans h₁)
    (by positivity : 0 ≤ w/16))
  exact le_of_eq (by unfold chance; ring)

end Layout

end Band

end XXZ
