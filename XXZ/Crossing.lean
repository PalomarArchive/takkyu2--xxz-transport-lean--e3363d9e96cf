module

public import XXZ.Comparison

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator Classical
open Real Piece

variable {L a b l r n : ℕ} {κ R D : ℝ} {Y : Op L}

def escape (κ : ℝ) (n : ℕ) := exp (-κ*((n:ℝ)+1))

theorem escape_pos (κ : ℝ) (n : ℕ) : 0 < escape κ n := exp_pos _

theorem escape_factor {d : ℕ} (hd : d ≤ n) (κ : ℝ) :
    escape κ (n-d) = exp (κ*d) * escape κ n := by
  rw [escape,escape,← exp_add,Nat.cast_sub hd]
  congr 1
  ring

theorem escape_full {d : ℕ} (hd : n < d) (hκ : 0 ≤ κ) :
    1 ≤ exp (κ*d) * escape κ n := by
  rw [escape,← exp_add]
  apply one_le_exp_iff.mpr
  have h : (n:ℝ)+1 ≤ d := by exact_mod_cast hd
  nlinarith

/-- Inductive local-approximation hypothesis available at all smaller radii `j < n`. -/
structure Enclosed (a b l r n : ℕ) (κ R : ℝ) (Y : Op L) : Prop where
  loc : Local (grow a b l r n) Y
  size : ‖Y‖ ≤ R
  inner : ∀ j < n, ∃ Z : Op L, Local (grow a b l r j) Z ∧ ‖Y-Z‖ ≤ escape κ j * R

namespace Piece

variable (p : Piece L a b)

theorem cross (ho : ¬p.inside (grow a b l r n))
    (ht : ¬Disjoint (↑p.I.points : Set ℕ) (grow a b l r n)) :
    l-n ∈ p.I.points ∨ r+n ∈ p.I.points := by
  rw [inside,Set.not_subset] at ho
  obtain ⟨i,hi,hout⟩ := ho
  obtain ⟨j,hj,hin⟩ := Set.not_disjoint_iff.mp ht
  have hm := p.fitted hi
  simp only [grow,Set.mem_inter_iff,Set.mem_Icc,hm,true_and,
    Finset.mem_coe,Span.mem_points] at hi hj hout hin ⊢
  omega

theorem apart (ho : ¬p.inside (grow a b l r n)) (hw : p.I.width ≤ n) :
    Disjoint (↑p.I.points : Set ℕ) (grow a b l r (n-p.I.width)) := by
  rw [inside,Set.not_subset] at ho
  obtain ⟨i,hi,hout⟩ := ho
  have hm := p.fitted hi
  apply Set.disjoint_left.mpr
  intro j hj hin
  simp only [grow,Set.mem_inter_iff,Set.mem_Icc,hm,true_and,
    Finset.mem_coe,Span.mem_points,Span.width] at hi hj hout hin hw
  omega

theorem outside_comm (hκ : 0 ≤ κ) (he : Enclosed a b l r n κ R Y)
    (ho : ¬p.inside (grow a b l r n)) :
    ‖liouv p.mat Y‖ ≤ 2*p.mass κ * (escape κ n*R) := by
  have hR := (norm_nonneg _).trans he.size
  have hw : ‖liouv p.mat Y‖ ≤ 2*‖p.mat‖ * ((exp (κ*p.I.width) * escape κ n)*R) := by
    by_cases h : p.I.width ≤ n
    · obtain ⟨Z,hZ,hb⟩ := he.inner (n-p.I.width) (by have := p.I.width_pos; omega)
      rw [escape_factor h] at hb
      have hx := norm_comm (le_refl ‖p.mat‖) hb
      rwa [liouv_sub,p.loc.liouv_zero hZ (p.apart ho h),sub_zero] at hx
    exact norm_comm le_rfl (he.size.trans (le_mul_of_one_le_left hR (escape_full (by omega) hκ)))
  exact hw.trans_eq (by unfold mass; ring)

theorem cross_comm (hκ : 0 ≤ κ) (he : Enclosed a b l r n κ R Y)
    (ho : ¬p.inside (grow a b l r n)) :
    ‖liouv p.mat Y‖ ≤ 2*(p.siteMass κ (l-n)+p.siteMass κ (r+n)) * (escape κ n*R) := by
  have hr := (norm_nonneg _).trans he.size
  have hs := mul_nonneg (escape_pos κ n).le hr
  have hl := p.siteMass_nonneg κ (l-n)
  have hu := p.siteMass_nonneg κ (r+n)
  by_cases ht : Disjoint (↑p.I.points : Set ℕ) (grow a b l r n)
  · rw [p.loc.liouv_zero he.loc ht,norm_zero]
    exact mul_nonneg (by positivity) hs
  apply (p.outside_comm hκ he ho).trans
  apply mul_le_mul_of_nonneg_right _ hs
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases p.cross ho ht with h|h
  · exact (show p.mass κ = p.siteMass κ (l-n) from (ite_eq_left h).symm).trans_le
      (le_add_of_nonneg_right hu)
  exact (show p.mass κ = p.siteMass κ (r+n) from (ite_eq_left h).symm).trans_le
    (le_add_of_nonneg_left hl)

end Piece

namespace Piece

theorem driver_comm (ps : Parts L a b) (hκ : 0 ≤ κ) (he : Enclosed a b l r n κ R Y) :
    ‖liouv (driver ps - driver (Piece.trim (grow a b l r n) ps)) Y‖ ≤
      2*(collect ps (siteMass κ (l-n))+collect ps (siteMass κ (r+n))) * (escape κ n*R) := by
  have hR := (norm_nonneg _).trans he.size
  have hh := mul_nonneg (escape_pos κ n).le hR
  induction ps with
  | nil => simp [driver,trim]
  | cons p ps ih =>
    rw [collect_cons,collect_cons,add_add_add_comm (p.siteMass _ _) _ (p.siteMass _ _),
      mul_add,add_mul]
    by_cases ho : p.inside (grow a b l r n)
    · have ht : trim (grow a b l r n) (p::ps) = p :: trim (grow a b l r n) ps :=
        List.filter_cons_of_pos (decide_eq_true ho)
      rw [ht]
      change ‖liouv (p.mat + driver ps - (p.mat+driver _)) Y‖ ≤ _
      rw [add_sub_add_left_eq_sub]
      exact ih.trans (le_add_of_nonneg_left (mul_nonneg
        (mul_nonneg (by norm_num) (add_nonneg (siteMass_nonneg _ _ _) (siteMass_nonneg _ _ _))) hh))
    have ht : trim (grow a b l r n) (p::ps) = trim (grow a b l r n) ps :=
      List.filter_cons_of_neg (by simpa using ho)
    rw [ht]
    change ‖liouv (p.mat + driver ps - driver _) Y‖ ≤ _
    rw [add_sub_assoc,add_liouv]
    exact sum_le_pair (p.cross_comm hκ he ho) ih

theorem Light.bound {ps : Parts L a b} (hp : Light κ D ps) (hκ : 0 ≤ κ)
    (he : Enclosed a b l r n κ R Y) :
    ‖liouv (driver ps - driver (Piece.trim (grow a b l r n) ps)) Y‖ ≤
      4*D * (escape κ n*R) := by
  apply (driver_comm ps hκ he).trans
  apply mul_le_mul_of_nonneg_right _
    (mul_nonneg (escape_pos _ _).le ((norm_nonneg _).trans he.size))
  linarith only [hp (l-n),hp (r+n)]

end Piece

end XXZ
