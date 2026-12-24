module

public import XXZ.Travel

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
variable {L : ℕ} {X Y A : Op L} {C : ℝ}

theorem evolve_deriv (Y A : Op L) (t : ℝ) :
    HasDerivAt (evolve Y A) (liouv Y (evolve Y A t)) t := by
  convert ((heat_deriv Y t).mul_const A).mul (heat_deriv' (-Y) t) using 1
  all_goals first | rfl | (simp only [evolve,liouv]; noncomm_ring)

def bridge (X Y A : Op L) (s : ℝ) := evolve X (evolve Y A s) (1-s)

theorem bridge_deriv (X Y A : Op L) (s : ℝ) :
    HasDerivAt (bridge X Y A)
      (evolve X (liouv (Y-X) (evolve Y A s)) (1-s)) s := by
  convert ((reflect_deriv X 1 s).mul (evolve_deriv Y A s)).mul (reflect_deriv' X 1 s) using 1
  all_goals first | rfl | (simp only [liouv,evolve,Pi.mul_apply]; noncomm_ring)

/-- Bounds the difference between two orthogonal skew-generated flows in terms
of the commutator of the omitted terms with the restricted observable. -/
theorem flow_compare (hx : Xᵀ = -X)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖liouv (X-Y) (evolve Y A s)‖ ≤ C) :
    ‖evolve X A 1 - evolve Y A 1‖ ≤ C := by
  have hb (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) :
      ‖evolve X (liouv (Y-X) (evolve Y A s)) (1-s)‖ ≤ C := by
    refine (norm_evolve hx _ _).trans ?_
    rw [← neg_sub X Y,show ∀ B D : Op L, liouv (-B) D = -liouv B D by
      intro B D; simp only [liouv]; noncomm_ring,norm_neg]
    exact h s ⟨hs.1,hs.2.le⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (bridge_deriv X Y A t).hasDerivWithinAt)
    hb 1 (by simp)
  rw [norm_sub_rev]
  simpa only [bridge,sub_self,sub_zero,evolve,heat_zero,one_mul,mul_one] using he

theorem norm_triangle {E : Type*} [NormedAddCommGroup E] (A B C : E) :
    ‖A-C‖ ≤ ‖A-B‖ + ‖B-C‖ := by
  simpa only [dist_eq_norm] using dist_triangle A B C

theorem flow_compare_rotate {U V : Op L} (hx : Xᵀ = -X) (hy : Yᵀ = -Y)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ‖liouv (X-Y) (rotate (V * heat (-Y) s) A)‖ ≤ C) :
    ‖rotate (U * heat (-X) 1) A - rotate (V * heat (-Y) 1) A‖ ≤
      ‖rotate U A - rotate V A‖ + C := by
  have hb := flow_compare (Y := Y) (A := rotate V A) hx
    (fun t ht => by rw [← heat_rotate hy,← rotate_seq]; exact h t ht)
  rw [rotate_seq,rotate_seq]
  apply (norm_triangle _ (rotate (heat (-X) 1) (rotate V A)) _).trans
  rw [← rotate_sub,heat_rotate hx _ (rotate V A),heat_rotate hy]
  exact add_le_add (norm_rotate_le (heat_orth hx _) _) hb

end XXZ
