module

public import XXZ.Jacobi

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


/-- Two distinct well sites `l < r` inside an open strip `[p, q)` with the
right endpoint excluded. -/
structure Wells where
  p : ℕ
  l : ℕ
  r : ℕ
  q : ℕ
  first : 0 < p
  left : p < l
  order : l < r
  right : r < q

def Wells.sep (F : Wells) := F.r - F.l

def Wells.free (F : Wells) (i : ℕ) : Prop :=
  F.p ≤ i ∧ i < F.q ∧ i ≠ F.l ∧ i ≠ F.r

def Wells.well (F : Wells) (i : ℕ) : Prop := i = F.l ∨ i = F.r

def windowE := Set.Icc (-999/1000:ℝ) (-96/100)

structure Medium (F : Wells) (t : ℝ) (V : ℕ → ℝ) : Prop where
  pos : 0 < t
  tiny : t ≤ 1/100000000
  regular : ∀ i, F.free i → V i ∈ Set.Icc (49/1000:ℝ) (1001/1000)

open Classical in
def rowAt (F : Wells) (t : ℝ) (V : ℕ → ℝ) (e : ℝ) (u : ℕ → ℝ) (i : ℕ) :=
  if F.free i then (V i-e)*u i - t*(u (i-1)+u (i+1)) else u i

variable {F : Wells} {t e e' : ℝ} {V u v : ℕ → ℝ} {i j : ℕ}

theorem Wells.l_mem (F : Wells) : F.l ∈ Ico F.p F.q :=
  mem_Ico.mpr ⟨F.left.le,F.order.trans F.right⟩

theorem Wells.r_mem (F : Wells) : F.r ∈ Ico F.p F.q :=
  mem_Ico.mpr ⟨(F.left.trans F.order).le,F.right⟩

theorem Wells.well_mem (hj : F.well j) : j ∈ Ico F.p F.q := by
  rcases hj with rfl|rfl
  · exact F.l_mem
  exact F.r_mem

theorem Wells.well_fixed (hj : F.well j) : ¬F.free j := by
  unfold well at hj
  unfold free
  grind

variable (hm : Medium F t V) (he : e ∈ windowE)

include hm he in
theorem Medium.bounds (hi : F.free i) :
    1009/1000 ≤ V i - e ∧ V i - e ≤ 2 := by
  have hn := hm.regular i hi
  constructor <;> linarith only [hn.1,hn.2,he.1,he.2]

include hm he in
theorem Medium.compare (hr : ∀ i, rowAt F t V e u i ≤ rowAt F t V e v i) :
    ∀ j, u j ≤ v j := by
  intro j
  by_contra! hj
  have hbound (k : ℕ) (hk : ¬F.free k) : u k ≤ v k := by
    simpa only [rowAt,ite_eq_right hk] using hr k
  have hf : F.free j := by by_contra hn; exact hj.not_ge (hbound _ hn)
  obtain ⟨i,hi,hmax⟩ := exists_max_image (Ico F.p F.q) (fun k => u k - v k)
    ⟨j,mem_Ico.mpr ⟨hf.1,hf.2.1⟩⟩
  have hpos := (sub_pos.mpr hj).trans_le (hmax j (mem_Ico.mpr ⟨hf.1,hf.2.1⟩))
  have hfree : F.free i := by
    by_contra hn
    exact (sub_pos.mp hpos).not_ge (hbound _ hn)
  have hpeak (k : ℕ) : u k - v k ≤ u i - v i := by
    by_cases hk : F.free k
    · exact hmax k (mem_Ico.mpr ⟨hk.1,hk.2.1⟩)
    exact (sub_nonpos.mpr (hbound k hk)).trans hpos.le
  have h₁ := hr i
  simp only [rowAt,ite_eq_left hfree] at h₁
  have h₂ : 2*t < V i-e := by linarith only [hm.tiny,(hm.bounds he hfree).1]
  linarith only [h₁,mul_lt_mul_of_pos_right h₂ hpos,
    mul_le_mul_of_nonneg_left (add_le_add (hpeak (i-1)) (hpeak (i+1))) hm.pos.le]

def extendVec {q : ℕ} (f : Fin q → ℝ) (i : ℕ) := if hi : i < q then f ⟨i,hi⟩ else 0

def finiteRows (F : Wells) (t : ℝ) (V : ℕ → ℝ) (e : ℝ) :
    (Fin F.q → ℝ) →ₗ[ℝ] (Fin F.q → ℝ) where
  toFun f i := rowAt F t V e (extendVec f) i
  map_add' := by
    intro f g
    funext i
    simp only [Pi.add_apply,rowAt,extendVec]
    split_ifs <;> ring
  map_smul' := by
    intro c f
    funext i
    simp only [RingHom.id_apply,Pi.smul_apply,rowAt,extendVec,smul_eq_mul]
    split_ifs <;> ring

include hm he in
theorem Medium.solvable (b : ℕ → ℝ) (hb : ∀ i, F.q ≤ i → b i = 0) :
    ∃ u : ℕ → ℝ, ∀ i, rowAt F t V e u i = b i := by
  have hi : Function.Injective (finiteRows F t V e) := by
    intro f g hfg
    have eq (i : ℕ) : rowAt F t V e (extendVec f) i = rowAt F t V e (extendVec g) i := by
      by_cases h : i < F.q
      · exact congrFun hfg ⟨i,h⟩
      have hf : ¬F.free i := fun he => h he.2.1
      simp [rowAt,hf,extendVec,h]
    funext i
    have e₁ := hm.compare he (fun j => (eq j).le) i
    have e₂ := hm.compare he (fun j => (eq j).ge) i
    simpa [extendVec] using le_antisymm e₁ e₂
  obtain ⟨f,hf⟩ := LinearMap.injective_iff_surjective.mp hi (fun i => b i)
  refine ⟨extendVec f,fun i => ?_⟩
  by_cases hh : i < F.q
  · exact congrFun hf ⟨i,hh⟩
  have hn : ¬F.free i := fun h => hh h.2.1
  simp [rowAt,hn,extendVec,hh,hb i (not_lt.mp hh)]

end Band

end XXZ
