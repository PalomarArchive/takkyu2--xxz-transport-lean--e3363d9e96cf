module

public import XXZ.Conditioned

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

open scoped Matrix.Norms.L2Operator
open Real
namespace Band


/-- Geometry of a resonant slot: two single-site exterior thermal buffers, two
equal-length guard intervals, and two tunable wells, with all site offsets
measured relative to the start of the slot. -/
structure Layout where
  k : ℕ
  d : ℕ
  depth : 1 ≤ k
  far : 8 ≤ d

namespace Layout

variable (G : Layout) {J Δ W t η u v x w c : ℝ}


def len := 10*G.k+4
def l := 1+G.len
def r := G.l+G.d
def c₀ := G.r+1
def m := G.c₀+G.len+1
def p := G.l-2*G.k
def q := G.c₀+2*G.k
def radius := 4*G.k-1

theorem len_pos : 0 < G.len := by unfold len; omega
theorem l_pos : 2 ≤ G.l := by have := G.len_pos; unfold l; omega
theorem lr : G.l < G.r := by have := G.far; unfold r; omega
theorem rm : G.r < G.m := by unfold m c₀; omega
theorem lm : G.l < G.m := G.lr.trans G.rm
theorem size : G.m = 20*G.k+G.d+11 := by unfold m c₀ r l len; omega
theorem size_min : 3 ≤ G.m := by rw [size]; omega
theorem size_max (hd : G.d ≤ G.k) : G.m ≤ 21*G.k+11 := by rw [size]; omega
theorem p_left : 4 ≤ G.p := by unfold p l len; omega
theorem q_right : G.q+3 ≤ G.m := by unfold m q len; omega
theorem pl : G.p < G.l := by have := G.depth; unfold p l len; omega
theorem rq : G.r < G.q := by unfold q c₀; omega
theorem pq : G.p < G.q := G.pl.trans (G.lr.trans G.rq)
theorem side_left : 1+2*G.radius+1 ≤ G.p-2 := by unfold radius p l len; omega
theorem side_right : G.q+2+2*G.radius+1 ≤ G.m-1 := by unfold radius q m len; omega
theorem edge : G.c₀+G.len = G.m-1 := by unfold m; omega

def frame : Wells := ⟨G.p,G.l,G.r,G.q,by have := G.p_left; omega,G.pl,G.lr,G.rq⟩
theorem sep : G.frame.sep = G.d := by simp [frame,Wells.sep,r]
theorem room : Interior G.frame (2*G.k) := by
  change G.p+2*G.k ≤ G.l ∧ G.r+2*G.k < G.q
  unfold p q c₀ l len
  omega

def leftIndex : Fin G.m := ⟨G.l,G.lm⟩
def rightIndex : Fin G.m := ⟨G.r,G.rm⟩
theorem distinct : G.leftIndex ≠ G.rightIndex := fun e => G.lr.ne (congrArg Fin.val e)

def start (b : Fin 2) := if b = 0 then 1 else G.c₀

def index (b : Fin 2) (i : Fin G.len) : Fin G.m :=
  ⟨G.start b + i,by
    have := G.lr
    have := i.isLt
    unfold start m c₀
    split <;> omega⟩

theorem index_inj : Function.Injective (fun a : Fin 2 × Fin G.len => G.index a.1 a.2) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ he
  have eq : G.start a + i.val = G.start b + j.val := congrArg Fin.val he
  have hli : 1+i.val < G.l := by unfold l; omega
  have hlj : 1+j.val < G.l := by unfold l; omega
  have hc : G.l < G.c₀ := G.lr.trans (by unfold c₀; omega)
  by_cases hab : a = b
  · subst b
    exact Prod.ext rfl (Fin.ext (Nat.add_left_cancel eq))
  unfold start at eq
  split_ifs at eq <;> omega

theorem index_ne (b : Fin 2) (i : Fin G.len) :
    G.index b i ≠ G.leftIndex ∧ G.index b i ≠ G.rightIndex := by
  have hx : 1+i.val < G.l := by unfold l; omega
  have := G.lr
  have he : G.start b + i.val < G.l ∨ G.r < G.start b + i.val := by
    unfold start c₀
    split <;> omega
  exact ⟨fun e => by have h : G.start b + i.val = G.l := congrArg Fin.val e; omega,
    fun e => by have h : G.start b + i.val = G.r := congrArg Fin.val e; omega⟩

def guards (y : Fields G.m) (b : Fin 2) (i : Fin G.len) := y (G.index b i)

theorem guards_measurable : Measurable G.guards := by unfold guards; fun_prop

def both (A : Set (Fields G.len)) := G.guards ⁻¹' Set.univ.pi (fun _ => A)

theorem both_iff {A : Set (Fields G.len)} {y : Fields G.m} :
    y ∈ G.both A ↔ ∀ b, G.guards y b ∈ A := by simp [both,Set.mem_pi]

theorem both_measurable {A : Set (Fields G.len)} (hA : MeasurableSet A) :
    MeasurableSet (G.both A) := by
  have he : G.both A = ⋂ b, (fun y => G.guards y b) ⁻¹' A := by
    ext y; simp [G.both_iff]
  rw [he]
  exact MeasurableSet.iInter fun b => hA.preimage (by unfold guards; fun_prop)

theorem both_probability (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {A : Set (Fields G.len)} (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin G.m => μ)).real (G.both A) =
      (Measure.pi (fun _ : Fin G.len => μ)).real A ^ 2 := by
  have hp : (Measure.pi (fun _ : Fin G.m => μ)).map G.guards =
      Measure.pi (fun _ : Fin 2 => Measure.pi (fun _ : Fin G.len => μ)) := by
    change (Measure.pi (fun _ : Fin G.m => μ)).map
      ((MeasurableEquiv.curry (Fin 2) (Fin G.len) ℝ) ∘
        (fun y (a : Fin 2 × Fin G.len) => y (G.index a.1 a.2))) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop),← Measure.infinitePi_eq_pi,
      Measure.map_infinitePi_infinitePi_of_inj G.index_inj,
      Measure.infinitePi_map_curry (fun (_ : Fin 2) (_ : Fin G.len) => μ)]
    simp only [Measure.infinitePi_eq_pi]
  have hm : MeasurableSet (Set.univ.pi (fun _ : Fin 2 => A)) := by
    rw [show Set.univ.pi (fun _ : Fin 2 => A) = ⋂ b : Fin 2,
      (fun y : Fin 2 → Fields G.len => y b) ⁻¹' A by ext; simp [Set.mem_pi]]
    exact MeasurableSet.iInter fun b => hA.preimage (measurable_pi_apply _)
  rw [Measure.real_def,both,← Measure.map_apply G.guards_measurable hm,hp,Measure.pi_pi,
    prod_const,card_univ,Fintype.card_fin,ENNReal.toReal_pow,Measure.real_def]

end Layout

end Band

end XXZ
