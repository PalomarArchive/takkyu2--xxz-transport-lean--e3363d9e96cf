module

public import XXZ.PairInterval

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


variable {F : Wells} {t η x w u v : ℝ} {m n : ℕ}

theorem ProfileWave.entry {h f : ℕ → ℝ} {e : ℝ} (hf : ProfileWave F t η h n e f) (i : ℕ) :
    f i ∈ Set.Icc (-8:ℝ) 8 := by
  apply abs_le.mp
  by_cases hi : i ∈ Ico F.p F.q
  · exact (single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) hi).trans hf.small
  rw [hf.zero i hi,abs_zero]
  norm_num

section
variable {S : Type} [TopologicalSpace S]

theorem all_closed {ι : Sort*} {P : S → ι → Prop}
    (hc : ∀ i, IsClosed {z | P z i}) : IsClosed {z | ∀ i, P z i} := by
  simpa only [Set.ofPred_forall] using isClosed_iInter hc

theorem profile_closed (F : Wells) (t η : ℝ) (n : ℕ)
    {h : S → ℕ → ℝ} {e : S → ℝ} {f : S → ℕ → ℝ}
    (hh : ∀ i, Continuous (fun y => h y i)) (he : Continuous e)
    (hf : ∀ i, Continuous (fun y => f y i)) :
    IsClosed {y | ProfileWave F t η (h y) n (e y) (f y)} := by
  have hz : IsClosed {y | OnStrip F.p F.q (f y)} := by
    apply all_closed
    intro i
    exact all_closed fun _ => isClosed_eq (hf i) continuous_const
  have heq : IsClosed {y | ∀ i ∈ Ico F.p F.q,
      hop (-2*t) 0 (fun j => h y j - η) (f y) i = e y*f y i} := by
    refine all_closed fun i => all_closed fun _ => isClosed_eq ?_ (he.mul (hf i))
    unfold hop
    fun_prop
  have hl : IsClosed {y | e y ∈ windowE} := isClosed_Icc.preimage he
  have hs : IsClosed {y | ∑ i ∈ Ico F.p F.q, |f y i| ≤ 8} :=
    isClosed_le (continuous_finsetSum _ fun i _ => (hf i).abs) continuous_const
  have h₁ : IsClosed {y | |f y F.p| ≤ 2*t^n} := isClosed_le (hf _).abs continuous_const
  have h₂ : IsClosed {y | |f y (F.q-1)| ≤ 2*t^n} := isClosed_le (hf _).abs continuous_const
  convert (hz.inter (heq.inter (hl.inter (hs.inter (h₁.inter h₂))))) using 1
  ext y
  exact ⟨fun h => ⟨h.zero,h.eqn,h.level,h.small,h.left,h.right⟩,
    fun ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ => ⟨⟨h₁,h₂⟩,h₃,h₄,h₅,h₆⟩⟩

end

abbrev Witness (m : ℕ) := Fields m × ℝ × ℝ × (ℕ → ℝ) × (ℕ → ℝ)

def records (m : ℕ) (F : Wells) (t η u v x w : ℝ) (n : ℕ) : Set (Witness m) :=
  {y | ∀ j, y.1 j ∈ Set.Icc (-1:ℝ) 1} ∩
  ({y | ProfileWave F t η (fromWord y.1) n y.2.1 y.2.2.2.1} ∩
  ({y | ProfileWave F t η (fromWord y.1) n y.2.2.1 y.2.2.2.2} ∩
  ({y | |y.2.1-y.2.2.1-x| ≤ w/4} ∩
  ({y | 1/500 ≤ |mix u v y.2.1 y.2.2.1|} ∩
   {y | t*(1/2:ℝ)^F.sep/3072 ≤ |moment F.p F.q 0 y.2.2.2.1 y.2.2.2.2|} ))))

theorem records_compact : IsCompact (records m F t η u v x w n) := by
  have h₀ : IsCompact {a : Fields m | ∀ j, a j ∈ Set.Icc (-1:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hf : IsCompact {f : ℕ → ℝ | ∀ j, f j ∈ Set.Icc (-8:ℝ) 8} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have he : IsCompact windowE := isCompact_Icc
  apply (h₀.prod (he.prod (he.prod (hf.prod hf)))).of_isClosed_subset
  · have hh (i : ℕ) : Continuous (fun y : Witness m => fromWord y.1 i) := by
      by_cases hi : i < m
      · simp only [fromWord,dite_eq_left hi]
        fun_prop
      simp only [fromWord,dite_eq_right hi]
      exact continuous_const
    refine IsClosed.inter (h₀.isClosed.preimage continuous_fst)
      (IsClosed.inter (profile_closed F t η n hh (by fun_prop) (fun i => by fun_prop))
      (IsClosed.inter (profile_closed F t η n hh (by fun_prop) (fun i => by fun_prop))
      (IsClosed.inter (isClosed_le (by fun_prop) continuous_const)
      (IsClosed.inter (isClosed_le continuous_const (by unfold mix; fun_prop))
        (isClosed_le continuous_const ?_)))))
    unfold moment innerSum
    fun_prop
  rintro y ⟨ha,h₁,h₂,_⟩
  exact ⟨ha,h₁.level,h₂.level,h₁.entry,h₂.entry⟩

def observed (m : ℕ) (F : Wells) (t η u v x w : ℝ) (n : ℕ) : Set (Fields m) :=
  {h | (∀ j, h j ∈ Set.Icc (-1:ℝ) 1) ∧ Pair F t η u v x w n (fromWord h)}

theorem observed_measurable : MeasurableSet (observed m F t η u v x w n) := by
  have eq : observed m F t η u v x w n = Prod.fst '' records m F t η u v x w n := by
    ext y
    constructor
    · rintro ⟨hy,e,e',f,g,he,hg,h₀,h₁,h₂⟩
      exact ⟨(y,e,e',f,g),⟨hy,he,hg,h₀,h₁,h₂⟩,rfl⟩
    rintro ⟨⟨a,e,e',f,g⟩,⟨ha,he,hg,h₀,h₁,h₂⟩,rfl⟩
    exact ⟨ha,e,e',f,g,he,hg,h₀,h₁,h₂⟩
  rw [eq]
  exact (records_compact.image continuous_fst).measurableSet

end Band

end XXZ
