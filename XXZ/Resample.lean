module

public import XXZ.GuardLayout

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


/-- Lower-bounds the measure of an event by resampling a single coordinate over
an admissible interval whose center may depend on all remaining coordinates. -/
theorem resample {m : ℕ} {W R : ℝ} (hw : 0 < W) (hr : 0 ≤ R) (i : Fin m)
    {A B : Set (Fields m)} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (he : ∀ h ∈ A, ∃ y : ℝ, ∀ z : ℝ, |z-y| ≤ R →
      z ∈ Set.Icc (-1:ℝ) 1 ∧ Function.update h i z ∈ B) :
    R * (Measure.pi (fun _ : Fin m => dividedLaw W)).real A ≤
        (Measure.pi (fun _ : Fin m => dividedLaw W)).real B := by
  let _ := divided_prob hw
  rw [← one_mul ((Measure.pi _).real B)]
  apply slice_compare _ i hA hB hr zero_le_one
  intro x
  rw [one_mul]
  rcases (sliced i x A).eq_empty_or_nonempty with h|⟨a,ha⟩
  · rw [h,measureReal_empty,mul_zero]
    exact measureReal_nonneg
  obtain ⟨y,hy⟩ := he (Function.update x i a) ha
  have hl : -1 ≤ y-R := (hy (y-R) (by rw [abs_le]; constructor <;> linarith)).1.1
  have hu : y+R ≤ 1 := (hy (y+R) (by rw [abs_le]; constructor <;> linarith)).1.2
  have hsub : Set.Icc (y-R) (y+R) ⊆ sliced i x B := by
    intro z hz
    have hz' := (hy z (abs_le.mpr
      ⟨by linarith only [hz.1],by linarith only [hz.2]⟩)).2
    rw [Function.update_idem] at hz'
    exact hz'
  apply (mul_le_of_le_one_right hr measureReal_le_one).trans
  apply le_trans _ (measureReal_mono (μ := dividedLaw W) hsub)
  rw [divided_Icc hw hl hu (by linarith)]
  exact le_of_eq (by ring)

theorem word_change {m : ℕ} (h : Fields m) (i : Fin m) (z : ℝ) :
    fromWord (Function.update h i z) = Function.update (fromWord h) i.val z := by
  funext j
  by_cases he : j = i.val
  · subst j; simp [fromWord]
  rw [Function.update_of_ne he]
  unfold fromWord
  split
  · rw [Function.update_of_ne (fun e => he (congrArg Fin.val e))]
  rfl


namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


def changes (A : Set (Fields G.len)) (c : ℝ) : Set (Fields G.m) :=
  G.both A ∩ ({h | |h G.leftIndex-c| ≤ 1/1000} ∩
    {h | ∀ i, i ≠ G.leftIndex → h i ∈ highFields})

def backdrop : Set (Fields G.m) :=
  {h | ∀ i, i ≠ G.leftIndex → i ≠ G.rightIndex → h i ∈ highFields}

def success (A : Set (Fields G.len)) (t η u v x w : ℝ) :=
  G.both A ∩ (G.backdrop ∩ observed G.m G.frame t η u v x w (2*G.k))

variable {A : Set (Fields G.len)} {h : Fields G.m}

theorem changes_measurable (hA : MeasurableSet A) (c : ℝ) : MeasurableSet (G.changes A c) := by
  refine (G.both_measurable hA).inter (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  exact (all_closed fun i => all_closed fun _ =>
    isClosed_Icc.preimage (continuous_apply i)).measurableSet

theorem success_measurable (hA : MeasurableSet A) :
    MeasurableSet (G.success A t η u v x w) := by
  have hb : IsClosed G.backdrop := all_closed fun i => all_closed fun _ => all_closed fun _ =>
    isClosed_Icc.preimage (continuous_apply i)
  exact (G.both_measurable hA).inter (hb.measurableSet.inter observed_measurable)

theorem guards_kept (hh : h ∈ G.both A) {j : Fin G.m}
    (hj : j = G.leftIndex ∨ j = G.rightIndex) (z : ℝ) :
    Function.update h j z ∈ G.both A := by
  rw [G.both_iff] at hh ⊢
  intro b
  have he : G.guards (Function.update h j z) b = G.guards h b := by
    funext i
    exact Function.update_of_ne (by
      rcases hj with rfl|rfl
      · exact (G.index_ne b i).1
      exact (G.index_ne b i).2) _ _
  rw [he]
  exact hh b

theorem left_basic (hc : TargetLevel u v c) {z : ℝ} (hz : |z-c| ≤ 1/1000) :
    z ∈ Set.Icc (-1:ℝ) 1 := by
  constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,hc.1.1,hc.1.2]

theorem first_field (hw : 0 < W) (hA : MeasurableSet A) (hc : TargetLevel u v c) :
    1/1000 * (Measure.pi (fun _ : Fin G.m => dividedLaw W)).real (allHigh G.m ∩ G.both A) ≤
      (Measure.pi (fun _ : Fin G.m => dividedLaw W)).real (G.changes A c) := by
  apply resample hw (by norm_num) G.leftIndex
    ((high_measurable _).inter (G.both_measurable hA)) (G.changes_measurable hA c)
  rintro h ⟨hl,hg⟩
  refine ⟨c,fun z hz => ⟨left_basic hc hz,G.guards_kept hg (Or.inl rfl) z,?_,?_⟩⟩
  · change |Function.update h G.leftIndex z G.leftIndex-c| ≤ _
    rwa [Function.update_self]
  intro i hi
  rw [Function.update_of_ne hi]
  exact hl i (Set.mem_univ _)

theorem background (hh : h ∈ G.changes A c) (i : ℕ) (hi : G.frame.free i) :
    fromWord h i ∈ Set.Icc (1/20:ℝ) 1 := by
  have hm : i < G.m := hi.2.1.trans_le (show G.q ≤ G.m by have := G.q_right; omega)
  rw [fromWord,dite_eq_left hm]
  exact hh.2.2 ⟨i,hm⟩ (fun e => hi.2.2.1 (congrArg Fin.val e))

theorem second_field (hw : 0 < W) (hA : MeasurableSet A)
    (ht : 0 < t) (ht' : t ≤ 1/100000000) (hη : |η| ≤ 1/1000000)
    (hx : 0 < x) (hx' : x ≤ 1/10000) (hw' : 0 < w) (hw'' : w ≤ x/4)
    (hu : u^2+v^2=1) (hc : TargetLevel u v c)
    (hd : t*x/256 ≤ t^G.d) (hd' : t^G.d ≤ x/256) :
    w/16 * (Measure.pi (fun _ : Fin G.m => dividedLaw W)).real (G.changes A c) ≤
      (Measure.pi (fun _ : Fin G.m => dividedLaw W)).real (G.success A t η u v x w) := by
  apply resample hw (by positivity) G.rightIndex (G.changes_measurable hA c)
    (G.success_measurable hA)
  intro h hh
  have hl : |fromWord h G.frame.l-c| ≤ 1/1000 := by
    change |fromWord h G.l-c| ≤ _
    rw [fromWord,dite_eq_left G.lm]
    exact hh.2.1
  obtain ⟨y,hy⟩ := successful_interval G.room (by rw [sep]; exact G.far) ht ht' hη hx hx' hw''
    hu hc (by rw [sep]; exact hd) (by rw [sep]; exact hd') (G.background hh) hl
  refine ⟨y,fun z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := hy z hz
  refine ⟨h₁,G.guards_kept hh.1 (Or.inr rfl) z,?_,?_,?_⟩
  · intro i hi hj
    rw [Function.update_of_ne hj]
    exact hh.2.2 _ hi
  · intro i
    by_cases hr : i = G.rightIndex
    · subst i; rwa [Function.update_self]
    rw [Function.update_of_ne hr]
    by_cases he : i = G.leftIndex
    · subst i; exact left_basic hc hh.2.1
    exact (Set.Icc_subset_Icc (by norm_num : (-1:ℝ) ≤ 1/20) le_rfl) (hh.2.2 i he)
  rw [word_change]
  exact h₂

end Layout

end Band

end XXZ
