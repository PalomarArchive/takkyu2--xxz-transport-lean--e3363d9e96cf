module

public import XXZ.Gauge

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


variable {L a : ℕ} {h : ℕ → ℝ} {A : Set (Fields G.len)} {β : ℝ}

def depthError (J Δ W : ℝ) := escape (decay J Δ W) G.radius
def baseMass (J Δ W β : ℝ) := coldFactor J Δ W β / 2^G.m

theorem start_end (b : Fin 2) : G.start b + G.len ≤ G.m := by
  have := G.lm
  have := G.edge
  unfold start
  unfold l at *
  split <;> omega

theorem read_guard (a : ℕ) (h : ℕ → ℝ) (W : ℝ) (b : Fin 2) :
    G.guards (divided W (window G.m a h)) b =
      divided W (window G.len (a+G.start b) h) := by
  funext i
  simp [guards,divided,window,index,Nat.add_assoc]

theorem event_wall (hw : 0 < W) (hl : a+G.m ≤ L) (hr : G.Rotates J Δ W A)
    (he : window G.m a h ∈ G.event A J Δ W u v x w) (b : Fin 2) :
    ∃ U : Op L, Wall J Δ h (a+G.start b) (a+G.start b+G.len) (decay J Δ W) U := by
  have hg := G.both_iff.mp he.1 b
  rw [G.read_guard] at hg
  obtain ⟨U,hU⟩ := hr _ hg
  have hb : a+G.start b+G.len ≤ L := by have := G.start_end b; omega
  refine ⟨_,wall_of_box hb G.len_pos (A := U) ?_⟩
  rw [← box_divided hw.ne']
  exact hU.smul W

theorem event_prepared (hw : 0 < W) (hl : a+G.m ≤ L) (hr : G.Rotates J Δ W A)
    (he : window G.m a h ∈ G.event A J Δ W u v x w) :
    ∃ P : Op L, Prepared J Δ h (a+1) (a+G.m-1) (a+G.p-2) (a+G.q+2)
      (G.depthError J Δ W) P := by
  obtain ⟨U,hU⟩ := G.event_wall hw hl hr he 0
  obtain ⟨V,hV⟩ := G.event_wall hw hl hr he 1
  rw [show G.start 0 = 1 by rfl,show a+1+G.len = a+G.l by rw [l,Nat.add_assoc]] at hU
  rw [show G.start 1 = G.c₀ by simp [start],
    show a+G.c₀+G.len = a+G.m-1 by have := G.edge; have := G.size_min; omega] at hV
  have h₁ := G.side_left
  have h₂ := G.side_right
  have h₃ := G.p_left
  have h₄ := G.pl
  have h₅ := G.lr
  have h₆ : G.c₀ ≤ G.q := by unfold q; omega
  exact seal_pair (by omega) (by omega) (by unfold c₀; omega) (by omega)
    (by omega) (by omega) hU hV

theorem field_floor (hs : Scales J Δ W) (he : window G.m a h ∈ G.event A J Δ W u v x w)
    (i : ℕ) (hi : i < G.m-2) (hi' : i ≠ G.l-1) (hi'' : i ≠ G.r-1) :
    4*coupling J Δ ≤ h (a+1+i) := by
  let j : Fin G.m := ⟨1+i,by omega⟩
  have h₁ : j ≠ G.leftIndex := fun eq => by
    have he' : 1+i = G.l := congrArg Fin.val eq
    omega
  have h₂ : j ≠ G.rightIndex := fun eq => by
    have he' : 1+i = G.r := congrArg Fin.val eq
    omega
  have h₃ : 1/20 ≤ h (a+(1+i))/W := (he.2.1 j h₁ h₂).1
  rw [le_div_iff₀ hs.positive,← Nat.add_assoc] at h₃
  linarith only [hs.high,h₃]

theorem event_mass (hs : Scales J Δ W) (hl : a+G.m ≤ L)
    (hh : ∀ k, |h k| ≤ W) (hβ : 0 ≤ β)
    (he : window G.m a h ∈ G.event A J Δ W u v x w) :
    G.baseMass J Δ W β ≤ avg J Δ h β (vac L (inset a G.m)) := by
  have hm := G.size_min
  have h₁ := local_population (L := L) (a := a+1) (m := G.m-2) (l := G.l-1) (r := G.r-1)
    (by omega) (by omega) (by omega) hs.small hh hβ (G.field_floor hs he)
  rw [show a+1+(G.m-2) = a+G.m-1 by omega] at h₁
  exact le_trans (div_le_div_of_nonneg_left (coldFactor_pos J Δ hs.positive.le hβ).le
    (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le G.m 2))) h₁

end Layout

end Band

end XXZ
