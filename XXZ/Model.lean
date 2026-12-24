module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Nat.Dist
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Peel
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Matrix Finset Filter Topology MeasureTheory

namespace XXZ

/-- Computational spin basis of the open chain `{0, ..., L - 1}`. -/
abbrev Config (L : ℕ) := Fin L → Bool
abbrev Op (L : ℕ) := Matrix (Config L) (Config L) ℝ

def coupling (J Δ : ℝ) := |J| / 2 + |Δ| / 4

variable {L : ℕ}

def zval (s : Config L) (x : ℕ) : ℝ :=
  if h : x < L then (if s ⟨x,h⟩ then 1/2 else -1/2) else 0

def spin (L x : ℕ) : Op L := diagonal fun s => zval s x

def exchange (a b : Fin L) : Op L :=
  Matrix.of fun s t => if s ∘ Equiv.swap a b = t then 1 else 0

/-- Nearest-neighbor bond across cut `k`, expressed via the spin-1/2 swap identity
as `(J / 2) * swap + (Δ - J) * S^z_{k-1} S^z_k - (J / 4) * I` for `0 < k < L`
and zero otherwise. -/
def link (L : ℕ) (J Δ : ℝ) (k : ℕ) : Op L :=
  if hk : 0 < k ∧ k < L then
    (J/2) • exchange ⟨k-1, lt_of_le_of_lt (Nat.sub_le k 1) hk.2⟩ ⟨k, hk.2⟩ +
    diagonal (fun s => (Δ-J) * zval s (k-1) * zval s k - J/4)
  else 0

def H (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) : Op L :=
  ∑ x ∈ range L, (h x • spin L x + link L J Δ x)

def density (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (u v : ℝ) (x : ℕ) : Op L :=
  u • spin L x + v • (h x • spin L x +
    (1/2 : ℝ) • (link L J Δ x + link L J Δ (x+1)))

def liouv {ι : Type} [Fintype ι] (A B : Matrix ι ι ℝ) := A * B - B * A

/-- Real skew-symmetric current across cut `k` (with `k` sites on the left);
multiplying by `i` yields the physical Hermitian current. -/
def current (A : Op L) (q : ℕ → Op L) (k : ℕ) : Op L :=
  liouv A (∑ x ∈ range k, q x)

def total (A : Op L) (q : ℕ → Op L) : Op L :=
  ∑ x ∈ range L, current A q (x+1)

theorem exchange_transpose (a b : Fin L) : (exchange a b)ᵀ = exchange a b := by
  ext s t
  have aux (i j : Config L) (e : i ∘ Equiv.swap a b = j) :
      j ∘ Equiv.swap a b = i := by
    subst j
    funext x
    simp
  simp only [transpose_apply, exchange, of_apply]
  simp only [show (t ∘ Equiv.swap a b = s) ↔ (s ∘ Equiv.swap a b = t) from
    ⟨aux t s, aux s t⟩]

theorem link_transpose (L : ℕ) (J Δ : ℝ) (k : ℕ) :
    (link L J Δ k)ᵀ = link L J Δ k := by
  unfold link
  split <;> simp [exchange_transpose]

theorem H_hermitian (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) : (H L J Δ h).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, H, transpose_sum, spin, link_transpose]

def basis (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) : Op L :=
  (H_hermitian L J Δ h).eigenvectorUnitary
def energies (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) : Config L → ℝ :=
  (H_hermitian L J Δ h).eigenvalues

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def gibbs (E : ι → ℝ) (β : ℝ) (i : ι) :=
  Real.exp (-β * E i) / ∑ j, Real.exp (-β * E j)

def rotate (U A : Matrix ι ι ℝ) := Uᵀ * A * U
def mean (E : ι → ℝ) (β : ℝ) (U A : Matrix ι ι ℝ) :=
  ∑ i, gibbs E β i * rotate U A i i
def variance (E : ι → ℝ) (β : ℝ) (U A : Matrix ι ι ℝ) :=
  ∑ i, ∑ j, (gibbs E β i + gibbs E β j) / 2 *
    (rotate U A i j - if i = j then mean E β U A else 0)^2

def km (β e : ℝ) : ℝ :=
  if β * e / 2 = 0 then 1 else Real.tanh (β * e / 2) / (β * e / 2)
def lorentz (y e : ℝ) := y^2 / (e^2 + y^2)
def F (μ : Measure ℝ) (y : ℝ) := ∫ e, lorentz y e ∂μ
def optical (β : ℝ) (μ : Measure ℝ) : Measure ℝ :=
  μ.withDensity (fun e => ENNReal.ofReal (km β e))

/-- Per-site symmetrized spectral measure in the energy eigenbasis. -/
def lines (L : ℕ) (E : ι → ℝ) (β : ℝ) (U A : Matrix ι ι ℝ) : Measure ℝ :=
  ∑ i, ∑ j, ENNReal.ofReal (((gibbs E β i + gibbs E β j) / 2 *
    (rotate U A i j)^2) / L) • Measure.dirac (E i - E j)

def spectrum (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ) (L : ℕ) : Measure ℝ :=
  lines L (energies L J Δ h) β (basis L J Δ h)
    (total (H L J Δ h) (density L J Δ h u v))

def WeakLimit (seq : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun L => ∫ e, f e ∂(seq L)) atTop (𝓝 (∫ e, f e ∂μ))

def Insulating (M : Measure ℝ) : Prop :=
  M {0} = 0 ∧
  Tendsto (fun y => M.real (Set.Icc (-y) y) / y) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun y => (∫ e, y / (e^2 + y^2) ∂M)) (𝓝[>] 0) (𝓝 0)

open ProbabilityTheory

/-- Continuous uniform single-site field law on `[-W, W]`, normalized by `2 W` for `W > 0`. -/
def fieldLaw (W : ℝ) : Measure ℝ := cond volume (Set.Icc (-W) W)
def disorder (W : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => fieldLaw W)

open Real

/-- Geometric waiting cost `a = exp(-log(W / g) / 512)` for a good block. -/
def cost (J Δ W : ℝ) := exp (-(log (W / coupling J Δ) / 64) / 8)
/-- Quasi-local rotation decay rate `b = (7 / 16) * log(W / g)` for a good block. -/
def decay (J Δ W : ℝ) := 28 * (log (W / coupling J Δ) / 64)
def kappa (a b : ℝ) := 2 * a / (a+b)
def exponent (a b : ℝ) := 2 - 2 * kappa a b
def rate (a b y : ℝ) := y ^ exponent a b * (1 - log y) ^ (2 + kappa a b)

/-!
Public specification predicates for bulk transport and absorption, kept
independent of the internal proof choices; the verified theorems are exposed
in `Solution.lean`.
-/

abbrev Family := ℝ → ℝ → ℝ → Measure ℝ

def Bulk (J Δ W : ℝ) (N : Family) : Prop :=
  ∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
    WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
    WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v))

def Upper (J Δ W : ℝ) (N : Family) : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2 + v^2 = 1 →
    (∀ y ∈ Set.Ioc (0:ℝ) (1/2), F (N β u v) y ≤ C * rate (cost J Δ W) (decay J Δ W) y) ∧
    Insulating (N β u v) ∧ Insulating (optical β (N β u v))

/-- Optical measure for the rescaled probe `u J^s / W + v J^e / W²`, pushed
forward by `e ↦ e / W`, with `β` in physical units (dimensionless inverse
temperature `β W`). -/
def scaled (N : Family) (W β u v : ℝ) : Measure ℝ :=
  (optical β (N β (u/W) (v/W^2))).map (fun e => e/W)

def Lower (J Δ W : ℝ) (N : Family) : Prop :=
  ∃ x₀ : ℝ, 0 < x₀ ∧ ∀ β : ℝ, 0 ≤ β → ∃ c : ℝ, 0 < c ∧
    ∀ u v : ℝ, u^2+v^2 = 1 → ∀ x ∈ Set.Ioo (0:ℝ) x₀, ∀ w ∈ Set.Ioc (0:ℝ) (x/4),
      c * w ^ (1 + 33/Real.log (W / coupling J Δ)) *
        x ^ (2 + 2/Real.log (W / coupling J Δ)) * (Real.log (1/x))^2 ≤
      (scaled N W β u v).real (Set.Ioo (x-w) (x+w))

def Transport : Prop :=
  ∀ J Δ W : ℝ, J*Δ ≠ 0 → coupling J Δ * Real.exp 4096 ≤ W →
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N ∧ Lower J Δ W N

/-- Per-site Gibbs expectation of the squared time integral of the physical
Hermitian total current in the energy eigenbasis over `[0, T]`. -/
def accumulated (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v T : ℝ) : ℝ :=
  let E := energies L J Δ h
  let A := rotate (basis L J Δ h) (total (H L J Δ h) (density L J Δ h u v))
  (∑ i, gibbs E β i * ∑ j, ‖∫ t in (0:ℝ)..T,
    Complex.exp ((↑(E i-E j) : ℂ) * Complex.I * t) * (Complex.I * (A i j : ℂ))‖^2) / L

/-- Time-integration spectral kernel `(T * sinc (T e / 2))²`, extending
continuously to `T²` at `e = 0`. -/
def timeKernel (T e : ℝ) := (T * Real.sinc (T*e/2))^2
def spread (μ : Measure ℝ) (T : ℝ) := ∫ e, timeKernel T e ∂μ

end XXZ
