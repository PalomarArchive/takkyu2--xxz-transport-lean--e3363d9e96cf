module

public import XXZ.Crossing

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real Piece

variable {L a b l r n : ℕ} {κ C D : ℝ} {U V A : Op L}

theorem grow_mono {i j : ℕ} (h : i ≤ j) :
    grow a b l r i ⊆ grow a b l r j := by
  intro x hx
  simp only [grow,Set.mem_inter_iff,Set.mem_Ico,Set.mem_Icc] at hx ⊢
  omega

/-- Approximates conjugation by `U` on a local observable using a restricted
rotation word supported inside the `n`-enlarged interval. -/
def Confined (a b l r n : ℕ) (κ C : ℝ) (U A : Op L) : Prop :=
  ∃ V : Op L, Travel a b κ C V ∧ Local (grow a b l r n) V ∧
    ‖rotate U A - rotate V A‖ ≤ 4*C * (escape κ n * ‖A‖)

def Smaller (a b l r n : ℕ) (κ : ℝ) (A : Op L) :=
  ∀ i < n, ∀ {D : ℝ} {V : Op L}, Travel a b κ D V → D ≤ 1/8 → Confined a b l r i κ D V A

theorem Smaller.enclosed (h : Smaller a b l r n κ A) (ha : Local (grow a b l r 0) A)
    (hv : Travel a b κ D V) (hd : D ≤ 1/8) (hl : Local (grow a b l r n) V) :
    Enclosed a b l r n κ ‖A‖ (rotate V A) := by
  refine ⟨hl.rotate (ha.mono (grow_mono (Nat.zero_le _))),norm_rotate_le hv.orth _,?_⟩
  intro i hi
  obtain ⟨W,_,hw,hb⟩ := h i hi hv hd
  exact ⟨_,hw.rotate (ha.mono (grow_mono (Nat.zero_le _))),
    hb.trans (mul_le_of_le_one_left (mul_nonneg (escape_pos _ _).le (norm_nonneg _)) (by linarith))⟩

theorem confine_word (hκ : 0 ≤ κ) (ha : Local (grow a b l r 0) A)
    (h : Smaller a b l r n κ A) (hu : Travel a b κ C U) (hc : C ≤ 1/8) :
    Confined a b l r n κ C U A := by
  induction hu with
  | nil => exact ⟨1,.nil,local_one,by simp⟩
  | @step E F W K hw hk ih =>
    obtain ⟨V,hv,hl,hb⟩ := ih (by linarith [hk.nonneg])
    obtain ⟨ps,rfl,hp⟩ := hk
    let ys := trim (grow a b l r n) ps
    have hf : Pulse a b κ F (driver ys) := ⟨ys,rfl,hp.trim _⟩
    have hg : Local (grow a b l r n) (driver ys) := trim_local _ _
    refine ⟨_,hv.step hf,hl.mul (hg.neg.heat _),?_⟩
    refine (flow_compare_rotate (driver_skew ps) hf.skew
      (C := 4*F * (escape κ n*‖A‖)) ?_).trans ((add_le_add_left hb _).trans_eq ?_)
    · intro t ht
      have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
      exact hp.bound hκ (h.enclosed ha (hv.at_time hf ht') hc (hl.mul (hg.neg.heat _)))
    ring

theorem Travel.confined (hu : Travel a b κ C U) (hκ : 0 ≤ κ) (hc : C ≤ 1/8)
    (ha : Local (grow a b l r 0) A) (n : ℕ) :
    Confined a b l r n κ C U A := by
  induction n using Nat.strong_induction_on generalizing C U with
  | ind n ih =>
    exact confine_word hκ ha (fun i hi _ _ hv hd => ih i hi hv hd) hu hc

/-- Quasi-local conjugation property that is preserved under operator-norm
limits of rotations. -/
def CloseLocal (a b : ℕ) (κ : ℝ) (U : Op L) :=
  ∀ l r : ℕ, ∀ A : Op L, Local (grow a b l r 0) A →
    ∀ n : ℕ, ∃ Y : Op L, Local (grow a b l r n) Y ∧ ‖Y‖ ≤ ‖A‖ ∧
      ‖rotate U A - Y‖ ≤ 1/2 * (escape κ n * ‖A‖)

theorem Travel.close (hu : Travel a b κ C U) (hκ : 0 ≤ κ) (hc : C ≤ 1/8) :
    CloseLocal a b κ U := by
  intro l r A ha n
  obtain ⟨V,hv,hl,hb⟩ := hu.confined hκ hc ha n
  exact ⟨_,hl.rotate (ha.mono (grow_mono (Nat.zero_le _))),norm_rotate_le hv.orth _,
    hb.trans (mul_le_mul_of_nonneg_right (by linarith)
      (mul_nonneg (escape_pos _ _).le (norm_nonneg _)))⟩

end XXZ
