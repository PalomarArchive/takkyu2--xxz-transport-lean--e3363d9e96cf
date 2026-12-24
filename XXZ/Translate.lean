module

public import XXZ.Extension

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real Piece

variable {L m a : ℕ} {C κ : ℝ} {A U : Op m}

def Span.translate (I : Span) (a : ℕ) : Span :=
  ⟨a+I.left,a+I.right,Nat.add_lt_add_left I.proper a⟩

@[simp] theorem Span.translate_width (I : Span) (a : ℕ) : (I.translate a).width = I.width := by
  simp only [translate,width]
  omega

theorem Span.point_translate {I : Span} {i : ℕ} (hi : i ∈ I.points) (a : ℕ) :
    a+i ∈ (I.translate a).points := by simpa [translate] using hi

theorem Span.point_origin {I : Span} {i a : ℕ} (hi : i ∈ (I.translate a).points) :
    i-a ∈ I.points := by
  simp only [Span.translate,Span.mem_points] at hi ⊢
  omega

namespace Piece

variable (hb : a+m ≤ L)

def lift (p : Piece m 0 m) : Piece L a (a+m) where
  I := p.I.translate a
  left := Nat.le_add_right _ _
  right := Nat.add_lt_add_left p.right _
  mat := embed hb p.mat
  skew := by rw [← embed_tpose,p.skew,map_neg]
  loc := embed_loc hb p.loc (fun _ hi => Span.point_translate hi _)

theorem lift_cost (p : Piece m 0 m) (κ : ℝ) (i : ℕ) :
    (p.lift hb).siteMass κ i ≤ p.siteMass κ (i-a) := by
  by_cases hi : i ∈ (p.I.translate a).points
  · rw [siteMass,ite_eq_left (show i ∈ (p.lift hb).I.points from hi),siteMass,
      ite_eq_left (Span.point_origin hi)]
    simp only [mass,lift,Span.translate_width]
    exact mul_le_mul_of_nonneg_left (norm_embed hb _) (exp_pos _).le
  rw [siteMass,ite_eq_right (show i ∉ (p.lift hb).I.points from hi)]
  exact siteMass_nonneg _ _ _

theorem driver_lift (ps : Parts m 0 m) :
    driver (ps.map (lift hb)) = embed hb (driver ps) := by
  induction ps with
  | nil => simp [driver]
  | cons p ps ih =>
    change embed hb p.mat + driver (ps.map (lift hb)) = embed hb (p.mat + driver ps)
    rw [ih,map_add]

end Piece

theorem Pulse.lift (h : Pulse 0 m κ C A) (hb : a+m ≤ L) :
    Pulse a (a+m) κ C (embed hb A) := by
  obtain ⟨ps,rfl,hp⟩ := h
  refine ⟨ps.map (Piece.lift hb),driver_lift hb _,fun i => ?_⟩
  rw [collect_map]
  exact (collect_le fun p _ => p.lift_cost hb _ _).trans (hp _)

theorem Travel.lift (h : Travel 0 m κ C U) (hb : a+m ≤ L) :
    Travel a (a+m) κ C (embed hb U) := by
  induction h with
  | nil => rw [map_one]; exact .nil
  | step _ hp ih =>
    rw [map_mul,embed_heat,map_neg]
    exact ih.step (hp.lift hb)

end XXZ
