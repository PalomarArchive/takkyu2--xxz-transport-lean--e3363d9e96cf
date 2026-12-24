module

public import XXZ.Initial
public import XXZ.Evolution

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator Classical
open Real

/-- Single real skew-symmetric generator term in a finite rotation driver, with
inclusive site endpoints. -/
structure Piece (L a b : ℕ) where
  I : Span
  left : a ≤ I.left
  right : I.right < b
  mat : Op L
  skew : matᵀ = -mat
  loc : Local (↑I.points : Set ℕ) mat

variable {L a b : ℕ} {κ C D : ℝ} {A B K U V : Op L} {S : Set ℕ}

namespace Piece

variable (p : Piece L a b)

def inside (S : Set ℕ) (p : Piece L a b) : Prop := (↑p.I.points : Set ℕ) ⊆ S

theorem fitted : p.inside (Set.Ico a b) := by
  intro i hi
  obtain ⟨hl,hr⟩ := Span.mem_points.mp hi
  exact ⟨p.left.trans hl,hr.trans_lt p.right⟩

def mass (κ : ℝ) (p : Piece L a b) := exp (κ*p.I.width)*‖p.mat‖

def siteMass (κ : ℝ) (i : ℕ) (p : Piece L a b) :=
  if i ∈ p.I.points then p.mass κ else 0

theorem mass_nonneg (κ : ℝ) : 0 ≤ p.mass κ := mul_nonneg (exp_pos _).le (norm_nonneg _)

theorem siteMass_nonneg (κ : ℝ) (i : ℕ) : 0 ≤ p.siteMass κ i := by
  rw [siteMass]
  split
  · exact p.mass_nonneg κ
  exact le_rfl

def scale (t : ℝ) (p : Piece L a b) : Piece L a b where
  I := p.I
  left := p.left
  right := p.right
  mat := t • p.mat
  skew := by rw [transpose_smul,p.skew,smul_neg]
  loc := p.loc.smul _

theorem scale_mass {t : ℝ} (ht : |t| ≤ 1) (κ : ℝ) (i : ℕ) :
    (p.scale t).siteMass κ i ≤ p.siteMass κ i := by
  simp only [scale,siteMass,mass,norm_smul,Real.norm_eq_abs]
  split
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht) (exp_pos _).le
  exact le_rfl

abbrev Parts (L a b : ℕ) := List (Piece L a b)

def driver (ps : Parts L a b) := collect ps mat

theorem scale_driver (ps : Parts L a b) (t : ℝ) :
    driver (ps.map (scale t)) = t • driver ps := by
  induction ps with
  | nil => simp [driver]
  | cons u us ih =>
    change t • u.mat + driver (us.map (scale t)) = t • (u.mat + driver us)
    rw [ih,smul_add]

theorem driver_local {ps : Parts L a b} (h : ∀ p ∈ ps, p.inside S) :
    Local S (driver ps) := by
  induction ps with
  | nil => exact local_zero
  | cons u us ih =>
    exact (u.loc.mono (h u List.mem_cons_self)).add
      (ih fun p hp => h p (List.mem_cons_of_mem _ hp))

theorem driver_skew (ps : Parts L a b) : (driver ps)ᵀ = -driver ps := by
  induction ps with
  | nil => simp [driver]
  | cons u us ih =>
    change (u.mat + driver us)ᵀ = -(u.mat + driver us)
    rw [transpose_add,u.skew,ih,neg_add]

def trim (S : Set ℕ) (ps : Parts L a b) := ps.filter fun p => decide (p.inside S)

theorem trim_local (S : Set ℕ) (ps : Parts L a b) : Local S (driver (trim S ps)) :=
  driver_local (fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2)

def Light (κ C : ℝ) (ps : Parts L a b) := ∀ i, collect ps (siteMass κ i) ≤ C

theorem Light.trim {ps : Parts L a b} (h : Light κ C ps) (S : Set ℕ) :
    Light κ C (Piece.trim S ps) := fun i =>
  (collect_filter_le ps _ fun _ _ => siteMass_nonneg _ _ _).trans (h i)

end Piece

open Piece

def Pulse (a b : ℕ) (κ C : ℝ) (K : Op L) : Prop :=
  ∃ ps : Parts L a b, driver ps = K ∧ Light κ C ps

namespace Pulse

theorem nonneg (h : Pulse a b κ C K) : 0 ≤ C := by
  obtain ⟨ps,_,hs⟩ := h
  exact (collect_nonneg fun _ _ => siteMass_nonneg _ _ _).trans (hs 0)

theorem skew (h : Pulse a b κ C K) : Kᵀ = -K := by
  obtain ⟨ps,rfl,_⟩ := h
  exact driver_skew _

theorem loc (h : Pulse a b κ C K) : Local (Set.Ico a b) K := by
  obtain ⟨ps,rfl,_⟩ := h
  exact driver_local fun _ _ => fitted _

theorem scale (h : Pulse a b κ C K) {t : ℝ} (ht : |t| ≤ 1) : Pulse a b κ C (t • K) := by
  obtain ⟨ps,rfl,hs⟩ := h
  refine ⟨ps.map (Piece.scale t),scale_driver _ _,fun i => ?_⟩
  rw [collect_map]
  exact (collect_le fun p _ => p.scale_mass ht κ i).trans (hs i)

theorem neg (h : Pulse a b κ C K) : Pulse a b κ C (-K) := by
  simpa only [neg_one_smul] using h.scale (by norm_num : |(-1:ℝ)| ≤ 1)

end Pulse

end XXZ
