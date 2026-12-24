module

public import XXZ.Expense
public import XXZ.Target

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ


open Real

/-- Local block-diagonalization hypothesis: events depend only on the `m`
fields inside each block, independent of the total volume, and the ambient
rotation acts as the identity on the exterior tensor factor. -/
def Diagonalization (J Δ W a b : ℝ) : Prop :=
  ∀ m : ℕ, 10 ≤ m → ∃ s : Set (Fin m → ℝ), MeasurableSet s ∧
    exp (-a*m) ≤ (boxLaw W m).real s ∧
    ∀ h : ℕ → ℝ, (∀ i, |h i| ≤ W) → ∀ x L : ℕ, x+m ≤ L → window m x h ∈ s →
      ∃ U : Op L, Rotation J Δ h x (x+m) (exp (-b)) U

/-- Finite-volume equal-time thermal variance control hypothesis. -/
def ThermalControl (J Δ W : ℝ) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ D : ℝ, 0 < D ∧ ∀ h : ℕ → ℝ, (∀ i, |h i| ≤ W) →
    ∀ β ∈ Set.Icc (0:ℝ) B, ∀ L : ℕ,
      VarControl (energies L J Δ h) β (basis L J Δ h) D

def Priced (J Δ W a b : ℝ) (h : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 10 ≤ m →
    ∀ᶠ N : ℕ in atTop, ∀ β D : ℝ, 0 ≤ D →
      VarControl (energies (N*m) J Δ h) β (basis (N*m) J Δ h) D →
      ∀ u v : ℝ, u^2+v^2 = 1 → ∀ y : ℝ, 0 < y →
      F (spectrum J Δ h β u v (N*m)) y ≤
        price D (budget J Δ W b) a * expense a b m y

variable {J Δ W a b D β u v : ℝ} {h : ℕ → ℝ} {N : Family}

theorem Diagonalization.priced (hg : Diagonalization J Δ W a b)
    (hw : 0 < W) (ha : 0 < a) (hb : 1 ≤ b) :
    ∀ᵐ h ∂disorder W, Priced J Δ W a b h := by
  unfold Priced
  rw [ae_all_iff]
  intro m
  by_cases hm : 10 ≤ m
  · obtain ⟨s,hs,hp,hr⟩ := hg m hm
    let _ := box_probability hw m
    have hp' : (boxLaw W m).real s ≤ 1 := by simp
    filter_upwards [all_sites hw, typical_boxes hw m s hs] with h hh ht _
    apply ht.expense hp hp' (by omega) ha hb hh
    intro n i hi hgood
    have e := Nat.mul_le_mul_right m (show i+1 ≤ n from mem_range.mp hi)
    rw [Nat.succ_mul] at e
    exact hr h hh _ _ e hgood
  · exact Eventually.of_forall fun _ he => (hm he).elim

theorem Priced.spectral {μ : Measure ℝ} (he : Priced J Δ W a b h)
    (hD : ∀ L, VarControl (energies L J Δ h) β (basis L J Δ h) D)
    (hd : 0 ≤ D) (hu : u^2+v^2 = 1) (hs : WeakLimit (spectrum J Δ h β u v) μ)
    (m : ℕ) (hm : 10 ≤ m) (y : ℝ) (hy : 0 < y) :
    F μ y ≤ price D (budget J Δ W b) a * expense a b m y := by
  have ht := (hs.lorentz hy).comp (mul_infty (by omega : 0 < m))
  refine le_of_tendsto ht ?_
  filter_upwards [he m hm] with n hn
  exact hn β D hd (hD _) u v hu y hy

theorem Priced.insulate {μ : Measure ℝ} (he : Priced J Δ W a b h)
    (ha : 0 < a) (hb : 1 ≤ b) (hab : 3*a < b)
    (hD : ∀ L, VarControl (energies L J Δ h) β (basis L J Δ h) D)
    (hd : 0 ≤ D) (hu : u^2+v^2 = 1) (hs : WeakLimit (spectrum J Δ h β u v) μ) :
    (∀ y ∈ Set.Ioc (0:ℝ) (1/2), F μ y ≤ price D (budget J Δ W b) a * overhead a b * rate a b y) ∧
    Insulating μ ∧ Insulating (optical β μ) := by
  let _ := hs.1
  obtain ⟨ht,hres⟩ := dc_from_blocks (μ := μ) ha.le (by linarith) hab
    (show 0 ≤ price D (budget J Δ W b) a by unfold price; positivity)
    (fun m hm y hy _ => he.spectral hD hd hu hs m hm y hy) β
  exact ⟨fun y hy => ht y hy.1 (by linarith [hy.2]),hres⟩

/-- Specializes the bulk transport upper bound to infinite temperature (`β = 0`),
where no thermal clustering hypothesis is needed. -/
theorem Diagonalization.infinite_temperature (hg : Diagonalization J Δ W a b)
    (hw : 0 < W) (ha : 0 < a) (hb : 1 ≤ b) (hab : 3*a < b) :
    ∀ᵐ h ∂disorder W, ∀ u v : ℝ, u^2+v^2 = 1 → ∀ μ : Measure ℝ,
      WeakLimit (spectrum J Δ h 0 u v) μ →
      (∀ y ∈ Set.Ioc (0:ℝ) (1/2), F μ y ≤ price 12 (budget J Δ W b) a * overhead a b * rate a b y) ∧
      Insulating μ ∧ Insulating (optical 0 μ) := by
  filter_upwards [hg.priced hw ha hb] with h he u v huv μ hs
  exact he.insulate ha hb hab (fun L => zero_control_physical L J Δ h) (by norm_num) huv hs

/-- Reduces the bulk transport upper bound to a local rotation input, a
variance estimate, and existence of the symmetrized weak limit, without taking
temperature-dependent almost-sure intersections. -/
theorem upper_of_local (hj : J*Δ ≠ 0) (hw : coupling J Δ * exp 4096 ≤ W)
    (hg : Diagonalization J Δ W (cost J Δ W) (decay J Δ W))
    (ht : ThermalControl J Δ W) (hn : Bulk J Δ W N) :
    Upper J Δ W N := by
  obtain ⟨_,hw',ha,ha',hb⟩ := strong_parameters hj hw
  have hb' : 1 ≤ decay J Δ W := by linarith
  have hab : 3 * cost J Δ W < decay J Δ W := by
    linarith [exp_le_one_iff.mpr (by norm_num : (-8:ℝ) ≤ 0)]
  let _ := disorder_probability hw'
  obtain ⟨ω,hω,he,hN⟩ := ((all_sites hw').and ((hg.priced hw' ha hb').and hn)).exists
  intro B hB
  obtain ⟨D,hD,hvar⟩ := ht B hB
  refine ⟨price D (budget J Δ W (decay J Δ W)) (cost J Δ W) *
    overhead (cost J Δ W) (decay J Δ W), ?_, ?_⟩
  · have := budget_pos J Δ (decay J Δ W) hw'.le
    unfold price overhead
    positivity
  · intro β hβ u v hu
    exact he.insulate ha hb' hab (hvar ω hω β hβ) hD.le hu (hN β hβ.1 u v).1

end XXZ
