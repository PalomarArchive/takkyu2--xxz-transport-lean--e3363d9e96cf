module

public import XXZ.Normalize
public import XXZ.Thermodynamic

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open Real
open scoped Matrix.Norms.L2Operator

variable {m L a : ℕ} {J Δ W κ : ℝ} {U A : Op m}

theorem embed_mag (hb : a+m ≤ L) :
    embed hb (mag m) = segM L a (a+m) := by
  rw [mag,map_sum,segM,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  exact sum_congr rfl (fun _ hi => embed_spin hb (mem_range.mp hi))

theorem embed_boxH (hb : a+m ≤ L) (hm : 0 < m) (J Δ : ℝ) (h : ℕ → ℝ) :
    embed hb (boxH J Δ (window m a h)) = segH L J Δ h a (a+m) := by
  have he := embed_seg hb J Δ (from_window a m h) hm (le_refl m)
  rw [segH_all,add_zero] at he
  exact he

theorem embed_fixed (hb : a+m ≤ L) (ha : pinch A = A) :
    pinch (embed hb A) = embed hb A := by
  have hf : diagonal (Matrix.diag A) = A := ha
  rw [← hf,embed_diag,pinch_diagonal]

theorem pinch_scalar (c : ℝ) (ha : pinch A = A) : pinch (c • A) = c • A := by
  have hf : diagonal (Matrix.diag A) = A := ha
  rw [← hf,← diagonal_smul,pinch_diagonal]

theorem BoxRotation.smul (h : BoxRotation κ A U) (c : ℝ) : BoxRotation κ (c • A) U := by
  refine ⟨h.orth,h.inv,h.mag,?_,h.locality⟩
  rw [rotate_smul]
  exact pinch_scalar _ h.energy

theorem BoxRotation.spin (h : BoxRotation κ A U) : pinch (rotate U (XXZ.mag m)) = rotate U (XXZ.mag m) := by
  rw [rotate,mul_assoc,← h.mag.eq,← mul_assoc,h.orth,one_mul,mag_diag,pinch_diagonal]

theorem BoxRotation.interval {h : ℕ → ℝ}
    (hu : BoxRotation κ (boxH J Δ (window m a h)) U) (hk : 0 < κ) (hm : 0 < m)
    (hb : a+m ≤ L) : Rotation J Δ h a (a+m) (exp (-κ)) (embed hb U) := by
  obtain ⟨hl,hf,hr⟩ := hu.locality a L hb
  refine ⟨hl,?_,?_,?_,?_,hf.spreads hk,hr.spreads hk⟩
  · rw [← embed_tpose,← map_mul,hu.orth,map_one]
  · rw [← embed_tpose,← map_mul,hu.inv,map_one]
  · rw [← embed_boxH hb hm,← embed_rotate]
    exact embed_fixed hb hu.energy
  rw [← embed_mag hb,← embed_rotate]
  exact embed_fixed hb hu.spin

/-- Constructs a measurable good-field event depending only on the `m` fields
of an isolated block, with probability at least `exp (-cost * m)` and exact
physical-unit diagonalizing rotations. -/
theorem physical_box (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hm : 0 < m) :
    ∃ E : Set (Fields m), MeasurableSet E ∧ exp (-cost J Δ W*m) ≤ (boxLaw W m).real E ∧
      ∀ x ∈ E, ∃ U : Op m, BoxRotation (decay J Δ W) (boxH J Δ x) U := by
  obtain ⟨hg,hp,_,_,hd⟩ := strong_parameters hj hw
  let _ := divided_prob hp
  have hl : 64 ≤ log (W/coupling J Δ)/64 := by unfold decay at hd; linarith
  obtain ⟨F,hF,hr,hx⟩ := strong_box hm hl (normal_small hg hp)
    (fun _ : Fin m => dividedLaw W) (fun _ => divided_thin hp)
  refine ⟨divided W ⁻¹' F,hF.preimage (divided_measurable W),?_,fun x he => ?_⟩
  · rw [Measure.real_def,← Measure.map_apply (divided_measurable W) hF,divided_pi hp]
    exact hr
  obtain ⟨U,hu⟩ := hx _ he
  exact ⟨U,by rw [← box_divided hp.ne']; exact hu.smul W⟩

theorem strong_diagonalization (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W) :
    Diagonalization J Δ W (cost J Δ W) (decay J Δ W) := by
  have hd := (strong_parameters hj hw).2.2.2.2
  intro m hm
  obtain ⟨E,hE,hp,hx⟩ := physical_box hj hw (show 0 < m by omega)
  refine ⟨E,hE,hp,fun h _ a L hb he => ?_⟩
  obtain ⟨U,hu⟩ := hx _ he
  exact ⟨_,hu.interval (by linarith) (by omega) hb⟩

/-- Establishes the bulk transport upper bound together with vanishing Drude
weight, central band average, and Abel DC limit simultaneously on one
probability-one event at all finite temperatures. -/
theorem transport_upper (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W) :
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N :=
  transport_upper_of_blocks J Δ hj hw (strong_diagonalization hj hw)

end XXZ
