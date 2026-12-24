module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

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

/-- Establishes the finite-volume boundary-current and polarization identities
together with the centered variational Lorentz upper bound for every real
spin-energy combination `(u, v)` and every trial polarization `P`. -/
theorem finite_response (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v : ℝ)
    (P : Op L) (y : ℝ) (hy : 0 < y) :
    current (H L J Δ h) (density L J Δ h u v) L = 0 ∧
    total (H L J Δ h) (density L J Δ h u v) =
      -liouv (H L J Δ h) (∑ x ∈ range L, (x : ℝ) • density L J Δ h u v x) ∧
    F (spectrum J Δ h β u v L) y ≤
      (variance (energies L J Δ h) β (basis L J Δ h)
        (total (H L J Δ h) (density L J Δ h u v) - liouv (H L J Δ h) P) +
        y^2 * variance (energies L J Δ h) β (basis L J Δ h) P) / L := by
  sorry

open scoped Matrix.Norms.L2Operator in
/-- Proves a temperature- and volume-uniform thermal variance bound for any sum
of local block operators (each supported on its block plus at most one adjacent
site on each side). -/
theorem thermal_variance (J Δ W B : ℝ) (hw : 0 ≤ W) (hb : 0 ≤ B) :
    ∃ D : ℝ, 0 < D ∧ ∀ h : ℕ → ℝ, (∀ x, |h x| ≤ W) →
    ∀ β ∈ Set.Icc (0:ℝ) B, ∀ L m : ℕ, 0 < m → ∀ n : ℕ, ∀ A : ℕ → Op L,
    (∀ i ∈ range n,
      let S := {x : ℕ | i*m ≤ x+1 ∧ x ≤ i*m+m}
      (∀ s t, A i s t ≠ 0 → ∀ x : Fin L, x.val ∉ S → s x = t x) ∧
      (∀ z : Config L, (∀ x : Fin L, x.val ∈ S → z x = false) →
        ∀ s t : Config L, A i (fun x => z x ^^ s x) (fun x => z x ^^ t x) = A i s t)) →
    variance (energies L J Δ h) β (basis L J Δ h) (∑ i ∈ range n, A i) ≤
      D * ∑ i ∈ range n, ‖A i‖^2 := by
  sorry

def WeakLimit (seq : ℕ → Measure ℝ) (μ : Measure ℝ) : Prop :=
  IsFiniteMeasure μ ∧ ∀ f : BoundedContinuousFunction ℝ ℝ,
    Tendsto (fun L => ∫ e, f e ∂(seq L)) atTop (𝓝 (∫ e, f e ∂μ))

open ProbabilityTheory

def fieldLaw (W : ℝ) : Measure ℝ := cond volume (Set.Icc (-W) W)
def disorder (W : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => fieldLaw W)

/-- Constructs one deterministic limiting family on a single probability-one
disorder event, simultaneously for all finite `β ≥ 0`, all `(u, v)`, and all
real bilateral exponential moments. -/
theorem thermodynamic_limit (J Δ W : ℝ) (hw : 0 < W) :
    ∃ N : ℝ → ℝ → ℝ → Measure ℝ,
      ∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
      WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
      WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v)) ∧
      (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (N β u v)) ∧
      ∀ t : ℝ, Tendsto (fun L => ProbabilityTheory.mgf id (spectrum J Δ h β u v L) t) atTop
        (𝓝 (ProbabilityTheory.mgf id (N β u v) t)) := by
  sorry

def Insulating (M : Measure ℝ) : Prop :=
  M {0} = 0 ∧
  Tendsto (fun y => M.real (Set.Icc (-y) y) / y) (𝓝[>] 0) (𝓝 0) ∧
  Tendsto (fun y => (∫ e, y / (e^2 + y^2) ∂M)) (𝓝[>] 0) (𝓝 0)

open Real

/-- Geometric waiting cost `a = exp(-log(W / g) / 512)` for a good block. -/
def cost (J Δ W : ℝ) := exp (-(log (W / coupling J Δ) / 64) / 8)
/-- Quasi-local rotation decay rate `b = (7 / 16) * log(W / g)` for a good block. -/
def decay (J Δ W : ℝ) := 28 * (log (W / coupling J Δ) / 64)
def kappa (a b : ℝ) := 2 * a / (a+b)
def exponent (a b : ℝ) := 2 - 2 * kappa a b
def rate (a b y : ℝ) := y ^ exponent a b * (1 - log y) ^ (2 + kappa a b)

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

/-- Proves that with the thermodynamic limit taken first, both the symmetrized
and optical measures have zero Drude atom, vanishing central band average, and
zero Abel DC limit, with low-frequency constants uniform on each bounded
inverse-temperature interval `[0, B]` and over all unit directions `(u, v)`. -/
theorem transport_vanishes (J Δ W : ℝ) (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    199/100 < exponent (cost J Δ W) (decay J Δ W) ∧
    ∃ N : Family, Bulk J Δ W N ∧
      ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
      ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2+v^2 = 1 →
        (∀ y ∈ Set.Ioc (0:ℝ) (1/2),
          let bound := C * rate (cost J Δ W) (decay J Δ W) y
          F (N β u v) y ≤ bound ∧ F (optical β (N β u v)) y ≤ bound ∧
          (optical β (N β u v)).real (Set.Icc (-y) y) ≤ 2*bound) ∧
        Insulating (N β u v) ∧ Insulating (optical β (N β u v)) := by
  sorry

/-- Establishes vanishing bulk transport together with positive-frequency
absorption on open intervals for the exact same limiting optical measure, with
frequencies in the lower bound measured in units of `W`. -/
theorem transport : Transport := by
  sorry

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

/-- Identifies the time-integrated Hermitian current fluctuation in every finite
chain with the spectral integral of `timeKernel T` against `spectrum`. -/
theorem integrated_response (L : ℕ) (J Δ : ℝ) (h : ℕ → ℝ) (β u v T : ℝ) :
    accumulated L J Δ h β u v T = spread (spectrum J Δ h β u v L) T := by
  sorry

/-- Unified strong-disorder theorem on a single probability-one disorder event:
establishes `0 < W`, `IsProbabilityMeasure (disorder W)`, `199 / 100 < exponent`,
simultaneous convergence of spectral, optical, rescaled, fixed-time integrated,
and exponential-moment observables, vanishing Drude, band, Abel, and Einstein
limits, and a temperature-uniform two-sided absorption lower bound and full
support on `[-z, z]` with independent window centers and half-widths. -/
theorem transport_bounds (J Δ W : ℝ) (hj : J*Δ ≠ 0)
    (hw : coupling J Δ * Real.exp 4096 ≤ W) :
    0 < W ∧ IsProbabilityMeasure (disorder W) ∧
    199/100 < exponent (cost J Δ W) (decay J Δ W) ∧
    ∃ N : Family, Bulk J Δ W N ∧ Upper J Δ W N ∧ Lower J Δ W N ∧
      (∀ᵐ h ∂disorder W, ∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ,
        WeakLimit (spectrum J Δ h β u v) (N β u v) ∧
        WeakLimit (fun L => optical β (spectrum J Δ h β u v L)) (optical β (N β u v)) ∧
        WeakLimit (fun L => (optical β (spectrum J Δ h β (u/W) (v/W^2) L)).map
          (fun e => e/W)) (scaled N W β u v) ∧
        (∀ T : ℝ, Tendsto (fun L => accumulated L J Δ h β u v T) atTop
          (𝓝 (spread (N β u v) T)) ∧
          Tendsto (fun L => spread (optical β (spectrum J Δ h β u v L)) T) atTop
            (𝓝 (spread (optical β (N β u v)) T))) ∧
        (∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) (N β u v)) ∧
        ∀ t : ℝ, Tendsto (fun L => ProbabilityTheory.mgf id (spectrum J Δ h β u v L) t) atTop
          (𝓝 (ProbabilityTheory.mgf id (N β u v) t))) ∧
      (∀ β : ℝ, 0 ≤ β → ∀ u v : ℝ, u^2+v^2 = 1 →
        let μ := N β u v
        (∀ T : ℝ, 0 < T →
          spread (optical β μ) T ≤ spread μ T ∧ spread μ T ≤ 5*T^2 * F μ T⁻¹) ∧
        Tendsto (fun T => spread μ T / T) atTop (𝓝 0) ∧
        Tendsto (fun T => spread (optical β μ) T / T) atTop (𝓝 0)) ∧
      ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ ∀ B : ℝ, 0 ≤ B → ∃ c : ℝ, 0 < c ∧
        ∀ β ∈ Set.Icc (0:ℝ) B, ∀ u v : ℝ, u^2+v^2 = 1 →
          Insulating (scaled N W β u v) ∧ Set.Icc (-z) z ⊆ (scaled N W β u v).support ∧
          ∀ x ∈ Set.Icc (-z) z, ∀ w ∈ Set.Ioc (0:ℝ) z,
            c * w ^ (1 + (65/2)/Real.log (W / coupling J Δ)) * (x^2+w^2) ≤
              (scaled N W β u v).real (Set.Ioo (x-w) (x+w)) := by
  sorry

end XXZ
