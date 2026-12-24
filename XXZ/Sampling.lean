module

public import XXZ.Embedding
public import XXZ.Sliding

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open scoped Matrix.Norms.L2Operator
variable {m L : ℕ} {W : ℝ}

def fromWord (z : Fin m → ℝ) (i : ℕ) : ℝ := if h : i < m then z ⟨i,h⟩ else 0

theorem from_window (a m : ℕ) (h : ℕ → ℝ) (i : ℕ) (hi : i < m) :
    fromWord (window m a h) i = h (a+i) := by rw [fromWord,dite_eq_left hi]; rfl

/-- Finite-box local observable depending continuously on the fields, inverse
temperature, probe direction, and Laplace parameter without requiring a
continuous eigenbasis choice. -/
def reading (J Δ β u v t : ℝ) (m k l n : ℕ) (z : Fin m → ℝ) :=
  state m J Δ (fromWord z) β 0 m (trimmed J Δ (fromWord z) u v t m k l n)

section
variable {X : Type} [TopologicalSpace X]

theorem heat_continuous {A : X → Op m} {t : X → ℝ} (hA : Continuous A) (ht : Continuous t) :
    Continuous (fun x => heat (A x) (t x)) := by
  have he : Continuous (NormedSpace.exp : Op m → Op m) := continuous_iff_continuousAt.mpr
    fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).continuousAt
  exact he.comp (ht.smul hA)

theorem state_continuous {A S : X → Op m} (hA : Continuous A) (hs : Continuous S)
    (hn : ∀ x, S x ≠ 0) : Continuous (fun x => expected (S x) (A x)) := by
  have hg : Continuous (fun x => gram (S x)) := hs.mul hs.matrix_transpose
  exact (hA.mul hg).matrix_trace.div hg.matrix_trace fun x => (gram_trace_pos (hn x)).ne'

variable {β u v t : X → ℝ} {z : X → Fin m → ℝ} (J Δ : ℝ)

theorem segment_continuous (hz : Continuous z) (a b : ℕ) :
    Continuous (fun x => segH m J Δ (fromWord (z x)) a b) := by
  have hz' (i : ℕ) : Continuous (fun x => fromWord (z x) i) := by
    unfold fromWord
    split <;> fun_prop
  unfold segH cell
  fun_prop

theorem cut_continuous (hz : Continuous z) (hu : Continuous u) (hv : Continuous v) (k : ℕ) :
    Continuous (fun x => cutCurrent m J Δ (fromWord (z x)) (u x) (v x) k) := by
  have hz' (i : ℕ) : Continuous (fun x => fromWord (z x) i) := by
    unfold fromWord
    split <;> fun_prop
  unfold cutCurrent liouv cell
  fun_prop

theorem reading_continuous (hz : Continuous z) (hβ : Continuous β) (hu : Continuous u)
    (hv : Continuous v) (ht : Continuous t) (k l n : ℕ) :
    Continuous (fun x => reading J Δ (β x) (u x) (v x) (t x) m k l n (z x)) := by
  have hs : Continuous (fun x => halfGibbs m J Δ (fromWord (z x)) (β x) 0 m) :=
    heat_continuous (segment_continuous J Δ hz 0 m).neg (hβ.div_const _)
  have hc : Continuous (fun x => core m J Δ (fromWord (z x)) k n) :=
    segment_continuous J Δ hz _ _
  have ha := ((heat_continuous hc ht).mul (cut_continuous J Δ hz hu hv k)).mul
    (heat_continuous hc.neg ht)
  have hb := cut_continuous J Δ hz hu hv l
  apply state_continuous _ hs (fun x => heat_ne _ _)
  exact (continuous_const (y := (1/2:ℝ))).smul ((ha.mul hb.matrix_transpose).add (ha.matrix_transpose.mul hb))

end

section
variable {K : Type} [TopologicalSpace K] [CompactSpace K]

theorem nonnegative_average (hw : 0 < W) (hm : 0 < m)
    (f : C((Fin m → ℝ) × K, ℝ)) (hp : ∀ p, 0 ≤ f p) :
    ∀ᵐ h ∂disorder W, ∀ b : K,
      Tendsto (avgUp (fun x => f (window m x h,b))) atTop
        (𝓝 (∫ z, f (z,b) ∂boxLaw W m)) := by
  filter_upwards [ae_all_iff.mpr (fun x => uniform_windows hw m x f)] with h hh b
  apply all_residues hm (fun _ => hp _)
  intro j
  unfold avgUp
  simpa only [Nat.add_comm j] using (hh j).tendsto_at b

theorem signed_average (hw : 0 < W) (hm : 0 < m) (f : C((Fin m → ℝ) × K, ℝ)) :
    ∀ᵐ h ∂disorder W, ∀ b : K,
      Tendsto (avgUp (fun x => f (window m x h,b))) atTop
        (𝓝 (∫ z, f (z,b) ∂boxLaw W m)) := by
  let p : C((Fin m → ℝ) × K, ℝ) := ⟨fun a => max (f a) 0,by fun_prop⟩
  let q : C((Fin m → ℝ) × K, ℝ) := ⟨fun a => max (-f a) 0,by fun_prop⟩
  have he : (f : (Fin m → ℝ) × K → ℝ) = fun a => p a - q a := by
    funext a
    change f a = max (f a) 0 - max (-f a) 0
    rcases le_total 0 (f a) with h|h <;> simp [*]
  filter_upwards [nonnegative_average hw hm p (fun _ => le_max_right _ _),
    nonnegative_average hw hm q (fun _ => le_max_right _ _)] with h hh hg b
  have hi (r : C((Fin m → ℝ) × K, ℝ)) : Integrable (fun z => r (z,b)) (boxLaw W m) :=
    box_integrable hw _ _ (by fun_prop)
  unfold avgUp
  simp only [he, integral_sub (hi p) (hi q),sum_sub_distrib,sub_div]
  exact (hh b).sub (hg b)

end

abbrev Box4 (N : ℕ) :=
  Set.Icc (-(N:ℝ)) N × Set.Icc (-(N:ℝ)) N × Set.Icc (-(N:ℝ)) N × Set.Icc (-(N:ℝ)) N

variable (J Δ : ℝ)

def statistics (h : ℕ → ℝ) (W : ℝ) (m k l n : ℕ) (β u v t : ℝ) : Prop :=
  Tendsto (avgUp (fun x => reading J Δ β u v t m k l n (window m x h))) atTop
    (𝓝 (∫ z, reading J Δ β u v t m k l n z ∂boxLaw W m))

theorem statistics_bounded (hw : 0 < W) (hm : 0 < m) (k l n N : ℕ) :
    ∀ᵐ h ∂disorder W, ∀ b : Box4 N, statistics J Δ h W m k l n
      b.1 b.2.1 b.2.2.1 b.2.2.2 := by
  let f : C((Fin m → ℝ) × Box4 N,ℝ) :=
    ⟨fun p => reading J Δ p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 m k l n p.1,
      reading_continuous J Δ continuous_fst (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) k l n⟩
  exact signed_average hw hm f

structure Representative (W : ℝ) (h : ℕ → ℝ) : Prop where
  bounded : ∀ x, |h x| ≤ W
  sampled : ∀ m : ℕ, 0 < m → ∀ k l n : ℕ, ∀ β u v t : ℝ, statistics J Δ h W m k l n β u v t

theorem representative_ae (hw : 0 < W) :
    ∀ᵐ h ∂disorder W, Representative J Δ W h := by
  have ha := ae_all_iff.mpr (fun m : ℕ => ae_all_iff.mpr (fun hm : 0 < m =>
    ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun l => ae_all_iff.mpr (fun n =>
      ae_all_iff.mpr (statistics_bounded J Δ hw hm k l n))))))
  filter_upwards [all_sites hw,ha] with h hh hs
  refine ⟨hh,?_⟩
  intro m hm k l n β u v t
  obtain ⟨N,hN⟩ := exists_nat_gt (|β|+|u|+|v|+|t|)
  have hb : |β| ≤ (N:ℝ) ∧ |u| ≤ N ∧ |v| ≤ N ∧ |t| ≤ N := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith [abs_nonneg β,abs_nonneg u,abs_nonneg v,abs_nonneg t]
  exact hs m hm k l n N (⟨β,abs_le.mp hb.1⟩,⟨u,abs_le.mp hb.2.1⟩,
    ⟨v,abs_le.mp hb.2.2.1⟩,⟨t,abs_le.mp hb.2.2.2⟩)

end XXZ
