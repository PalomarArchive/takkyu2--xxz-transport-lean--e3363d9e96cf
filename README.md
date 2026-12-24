# Vanishing DC Spin and Energy Transport with Gapless Absorption in the Strongly Disordered One-Dimensional XXZ Chain

Consider the open one-dimensional spin-1/2 XXZ chain on sites
$0, 1, \dots, L - 1$ with independent random longitudinal fields $h_x$
distributed uniformly on $[-W, W]$:

$$
H_L
  = \sum_{x = 0}^{L - 2} \Bigl[
      J \bigl(S_x^x S_{x + 1}^x + S_x^y S_{x + 1}^y\bigr)
      + \Delta S_x^z S_{x + 1}^z
    \Bigr]
    + \sum_{x = 0}^{L - 1} h_x S_x^z.
$$

In the full Gibbs state over all magnetization sectors (including the
normalized trace at infinite temperature $\beta = 0$), assume nonzero exchange
and interaction ($J \Delta \ne 0$) and strong disorder:

$$
g = \frac{\lvert J \rvert}{2} + \frac{\lvert \Delta \rvert}{4},
\qquad
W \ge g \exp(4096).
$$

This conservative threshold is a sufficient condition rather than an estimate
of a phase boundary. Writing $Q_x(u, v)$ for the real linear combination of the
site spin density $S_x^z$ (coefficient $u$) and local energy density (assigning
each site its field term plus half of each adjacent bond, coefficient $v$), the
physical Hermitian current across cut $k \in \lbrace 1, \dots, L \rbrace$ is
$\mathrm{i} [H_L, \sum_{x = 0}^{k - 1} Q_x(u, v)]$; the boundary cut $k = L$
carries zero current, and the total current is the sum over all cuts. Writing
$A$ for the real skew-symmetric matrix before multiplication by $\mathrm{i}$,
$U_L$ for a real orthonormal eigenbasis of $H_L$ with energy eigenvalues $E_i$,
$\widetilde{A} = U_L^\top A U_L$ for $A$ in that eigenbasis, and
$p_i = e^{-\beta E_i} / Z_L$ for the Gibbs weights, define the per-site
symmetrized spectral measure $N_L$ and Kubo–Mori optical measure $M_L$:

$$
N_L = \frac{1}{L} \sum_{i, j}
  \frac{p_i + p_j}{2} \widetilde{A}_{ij}^2\thinspace \delta_{E_i - E_j},
\qquad
dM_L(e) = \frac{\tanh(\beta e / 2)}{\beta e / 2}\thinspace dN_L(e),
$$

where the Kubo–Mori weight evaluates to $1$ at $\beta e / 2 = 0$ (removing the
trivial factor linear in $\beta$ that vanishes at $\beta = 0$).

This standalone Lean 4.36.0 / Mathlib v4.36.0 formalization proves
unconditionally—without assuming level-spacing hypotheses, infinite-volume
local integrals of motion, or external clustering theorems—that **vanishing
bulk spin and energy transport coexists with gapless two-sided low-frequency
absorption in the exact same deterministic thermodynamic optical measure**:

**1. Common deterministic thermodynamic limit.** On a single probability-one
disorder event, $N_L \to N$ and $M_L \to M$ converge weakly as $L \to \infty$
simultaneously for **every** finite $\beta \ge 0$ and **every** real
$(u, v) \in \mathbb{R}^2$, together with all bilateral exponential moments of
$N_L$ (these already hold for any $W > 0$ without assuming $J \Delta \ne 0$ or
strong disorder), all fixed-time integrated-current mean squares, and the
rescaled optical measures. The thermodynamic limit is always taken first.

**2. Low-frequency upper bound, vanishing DC transport, and Einstein limits.**
Set $\lambda = \log(W / g)$, $a = \exp(-\lambda / 512)$,
$b = 7 \lambda / 16$, $\kappa = 2 a / (a + b)$, and $s = 2 - 2 \kappa > 1.99$.
For every finite $B \ge 0$, there exists $C_B > 0$ such that for all
$0 \le \beta \le B$, all unit directions $u^2 + v^2 = 1$, and all
$0 < y \le 1/2$, writing $B_y = C_B\thinspace y^s (1 - \log y)^{2 + \kappa}$,
each of $F_N(y)$, $F_M(y)$, and $\tfrac{1}{2} M([-y, y])$ is bounded above by
$B_y$, which together with the immediate definition inequalities yields

$$
\frac{1}{2} M\bigl([-y, y]\bigr)
  \le F_M(y)
  \le F_N(y)
  \le C_B\thinspace y^s (1 - \log y)^{2 + \kappa},
\qquad
F_\mu(y) = \int_{\mathbb{R}} \frac{y^2}{e^2 + y^2}\thinspace d\mu(e).
$$

Consequently, both $\mu = N$ and $\mu = M$ satisfy `Insulating μ`: zero Drude
weight ($\mu(\lbrace 0 \rbrace) = 0$), vanishing central band average
($\lim_{y \downarrow 0} \mu([-y, y]) / y = 0$), and vanishing Abel DC limit
($\lim_{y \downarrow 0} \int_{\mathbb{R}} [y / (e^2 + y^2)]\thinspace d\mu(e) = 0$).
Moreover, for every real observation time $T \in \mathbb{R}$, the per-site
mean square of the time-integrated physical Hermitian current converges at fixed
$T$ to $V_N(T) = \int_{\mathbb{R}} T^2 \thinspace \mathrm{sinc}^2(T e / 2)\thinspace dN(e)$
(where $\mathrm{sinc}(r) = \sin(r) / r$ with $\mathrm{sinc}(0) = 1$), and
similarly for $V_M(T)$. For every $T > 0$, these satisfy
$V_M(T) \le V_N(T) \le 5 T^2 F_N(1 / T)$, yielding vanishing Einstein ratios
$V_N(T) / T \to 0$ and $V_M(T) / T \to 0$ as $T \to \infty$.

**3. Gapless two-sided absorption and full neighborhood support.** For
$u^2 + v^2 = 1$, let $\widehat{M}$ denote the limiting optical measure $M$ for
the rescaled probe $u \mathcal{J}^s / W + v \mathcal{J}^e / W^2$ pushed forward
by $e \mapsto e / W$ (keeping $\beta$ in physical units, so the dimensionless
inverse temperature is $\beta W$). There exists a single
temperature-independent threshold $z \in (0, 1]$ such that for every finite
$B \ge 0$ there exists $c_B > 0$ satisfying, uniformly for all
$0 \le \beta \le B$, all $u^2 + v^2 = 1$, all $\lvert x \rvert \le z$, and all
$0 < w \le z$ (including windows crossing zero),

$$
\widehat{M}\bigl((x - w, x + w)\bigr)
  \ge c_B\thinspace w^{1 + 32.5 / \lambda} \bigl(x^2 + w^2\bigr).
$$

In particular, $[-z, z] \subseteq \mathrm{supp}\thinspace \widehat{M}$,
$\widehat{M}((-w, w)) \ge c_B w^{3 + 32.5 / \lambda}$ at $x = 0$, and
`Insulating` holds for $\widehat{M}$ itself. On positive-frequency subwindows
$0 < w \le x / 4$ below a temperature-independent threshold $x_0 > 0$,
[`XXZ.transport`](Challenge.lean#L238) also proves that for every finite
$\beta \ge 0$ there exists $c_\beta > 0$ satisfying the Mott-type resonant-pair
lower bound

$$
\widehat{M}\bigl((x - w, x + w)\bigr)
  \ge c_\beta\thinspace w^{1 + 33 / \lambda} x^{2 + 2 / \lambda}
      \bigl(\log(1 / x)\bigr)^2.
$$

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

The flagship theorem is [`XXZ.transport_bounds`](Challenge.lean#L266), which
combines `0 < W`, `IsProbabilityMeasure (disorder W)`, `199 / 100 < exponent`,
the common thermodynamic limit, low-frequency upper bounds, Einstein limits,
positive-frequency resonant-pair lower bound, temperature-uniform two-sided
interval lower bound, and full support on $[-z, z]$ for a single deterministic
family $N$. Altogether, [comparator.json](comparator.json) specifies seven
comparison targets in the `XXZ` namespace checked by Lake Comparator.
[Challenge.lean](Challenge.lean) (297 physical lines, 14,694 bytes) imports
only 15 pinned `Mathlib` submodules and places a single intentional `by sorry`
placeholder at each of the seven theorem statements.
[Solution.lean](Solution.lean) proves all seven targets from [`XXZ/`](XXZ/)
without importing `Challenge.lean`, contains zero `sorry` placeholders, and
depends solely on Lean's three standard axioms (`propext`, `Classical.choice`,
and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`finite_response`](Challenge.lean#L123) | For every chain length $L \in \mathbb{N}$ (trivially $0 \le 0$ at $L = 0$ under Lean's `/ 0 = 0` convention), couplings $(J, \Delta)$, fields $h$, inverse temperature $\beta$, coefficients $(u, v)$, trial polarization $P$, and $y > 0$, proves vanishing boundary current at cut $L$, the exact polarization identity `total = -liouv H (∑ x • density x)`, and the centered finite-box variational Lorentz bound. | [Solution](Solution.lean#L15) |
| [`thermal_variance`](Challenge.lean#L138) | For every $W \ge 0$ and $B \ge 0$, proves a volume- and block-size-independent constant $D > 0$ bounding the thermal Gibbs variance of any sum of local block operators (each supported on block $i$ plus at most one adjacent site on each side) by $D \sum_i \lVert A_i \rVert^2$, uniformly over $\lvert h_x \rvert \le W$ and $\beta \in [0, B]$. | [Solution](Solution.lean#L31) |
| [`thermodynamic_limit`](Challenge.lean#L163) | For every $W > 0$ (without assuming $J \Delta \ne 0$ or strong disorder), constructs one deterministic family $N$ and one probability-one disorder event on which both `spectrum` and `optical` converge weakly and all real bilateral exponential moments of `spectrum` converge to those of $N$, simultaneously for all $\beta \ge 0$ and all $u, v \in \mathbb{R}$. | [Solution](Solution.lean#L51) |
| [`transport_vanishes`](Challenge.lean#L222) | For $J \Delta \ne 0$ and $W \ge g \exp(4096)$, proves $s > 1.99$ and establishes the temperature-uniform Lorentz and central-band upper bounds $F_N(y) \le B_y$, $F_M(y) \le B_y$, and $M([-y, y]) \le 2 B_y$ (with $B_y = C_B y^s (1 - \log y)^{2 + \kappa}$) together with `Insulating` for both $N$ and $M$ on a common probability-one event. | [Solution](Solution.lean#L65) |
| [`transport`](Challenge.lean#L238) | Proves the closed predicate `XXZ.Transport`: for every $J \Delta \ne 0$ and $W \ge g \exp(4096)$, constructs a single deterministic family $N$ satisfying `Bulk`, `Upper`, and the positive-frequency open-interval lower bound `Lower`. | [Solution](Solution.lean#L92) |
| [`integrated_response`](Challenge.lean#L256) | For every chain length $L$, couplings $(J, \Delta)$, fields $h$, inverse temperature $\beta$, coefficients $(u, v)$, and real observation time $T \in \mathbb{R}$ (including $L = 0$, $T = 0$, negative $T$, and degenerate energy differences $E_i = E_j$), proves that the Gibbs mean square of the time-integrated Hermitian current `accumulated` equals the spectral integral `spread (spectrum ...) T` of $T^2 \thinspace \mathrm{sinc}^2(T e / 2)$. | [Solution](Solution.lean#L97) |
| [`transport_bounds`](Challenge.lean#L266) | Unified strong-disorder theorem on a single family $N$: proves `0 < W`, `IsProbabilityMeasure (disorder W)`, `199 / 100 < exponent`, `Bulk`, `Upper`, `Lower`, simultaneous almost-sure convergence of rescaled optical measures, fixed-time integrated fluctuations (for all $T \in \mathbb{R}$), and bilateral exponential moments, the inequality $V_M(T) \le V_N(T) \le 5 T^2 F_N(1 / T)$ (for $T > 0$) with vanishing Einstein ratios, and the temperature-uniform two-sided lower bound $\widehat{M}((x - w, x + w)) \ge c_B w^{1 + 32.5 / \lambda} (x^2 + w^2)$ with $[-z, z] \subseteq \mathrm{supp}\thinspace \widehat{M}$ and `Insulating` for $\widehat{M}$. | [Solution](Solution.lean#L107) |

## Reading the specification

All seven theorems are stated directly in physical units for arbitrary real
couplings $(J, \Delta)$, disorder half-width $W$, and finite inverse
temperature $\beta \ge 0$. Downstream consequences—including the
origin-centered bound $\widehat{M}((-w, w)) \ge c_B w^{3 + 32.5 / \lambda}$,
the arbitrary exponent $3 + \delta$ bound for
$\log(W / g) \ge \max(4096, 32.5 / \delta)$, and explicit specialization to
pure spin $(1, 0)$ and pure energy $(0, 1)$ currents—are checked directly from
`Solution` alone in [`scripts/Downstream.lean`](scripts/Downstream.lean).

| Component | Meaning |
| --- | --- |
| [Spin chain and Hamiltonian](Challenge.lean#L27) | `Config L = Fin L → Bool` and `Op L = Matrix (Config L) (Config L) ℝ`. `link L J Δ k` implements the nearest-neighbor bond across cut $k$ via the spin-1/2 swap identity $(J / 2)\thinspace \mathrm{swap} + (\Delta - J) S_{k - 1}^z S_k^z - (J / 4) I$ for $0 < k < L$ (and $0$ otherwise), and `H L J Δ h` sums all on-site fields $h_x S_x^z$ and internal bonds. |
| [Currents and spectral measures](Challenge.lean#L54) | `density L J Δ h u v x` forms $u S_x^z + v \bigl(h_x S_x^z + \tfrac{1}{2}(h_{x - 1, x} + h_{x, x + 1})\bigr)$ (using `link L J Δ x` and `link L J Δ (x + 1)`). `current` and `total` store the real skew commutator matrices $A_k = [H_L, \sum_{x < k} Q_x]$ and $A = \sum_{k = 1}^{L} A_k$. `basis` and `energies` come from `H_hermitian`, `gibbs` gives $e^{-\beta E_i} / Z_L$, `lines` and `spectrum` build $N_L$, and `optical` multiplies by `km β e` $= \tanh(\beta e / 2) / (\beta e / 2)$. |
| [Disorder and weak limits](Challenge.lean#L150) | `fieldLaw W` is the uniform probability measure on $[-W, W]$ for $W > 0$, and `disorder W` is the product measure `Measure.infinitePi` on $\mathbb{N} \to \mathbb{R}$. `WeakLimit` asserts finite-measure convergence against all bounded continuous functions on $\mathbb{R}$. |
| [Upper bounds and insulation](Challenge.lean#L173) | `cost`, `decay`, `kappa`, `exponent`, and `rate` define $a, b, \kappa, s$, and $y^s (1 - \log y)^{2 + \kappa}$. `Insulating μ` bundles $\mu(\lbrace 0 \rbrace) = 0$, $\mu([-y, y]) / y \to 0$, and $\int [y / (e^2 + y^2)]\thinspace d\mu \to 0$ as $y \downarrow 0$. `Upper` enforces these together with the uniform Lorentz bound on $[0, B]$. |
| [Rescaled absorption and time response](Challenge.lean#L204) | `scaled N W β u v` pushes `optical β (N β (u / W) (v / W^2))` forward by $e \mapsto e / W$. `Lower` states the positive-frequency open-interval bound. `accumulated` computes the Gibbs expectation of $\lvert \int_0^T e^{\mathrm{i}(E_i - E_j) t} (\mathrm{i} \widetilde A_{ij})\thinspace dt \rvert^2 / L$, and `spread` integrates `timeKernel T e` $= (T \thinspace \mathrm{sinc}(T e / 2))^2$. |

Independent exact rational arithmetic checks on open chains of lengths
$L = 2, 3, 4$ ($J = 1$, $\Delta = 3/4$) in
[`scripts/finite_checks.py`](scripts/finite_checks.py) verify the swap-to-Pauli
bond identity, total magnetization conservation, vanishing boundary current,
the exact polarization identity, skew-symmetry, infinite-temperature spectral
total masses ($\frac{L - 1}{L} \frac{J^2}{8}$ for pure spin current),
variational scalar equality, and the rational lower bound on `exponent` at
$\lambda = 4096$.

## How the proof works

The formal proof constructs one deterministic family $N$ and proves both the
upper and lower transport bounds on that exact same family in seven stages:

1. **Finite-box continuity and variational Lorentz bound.**
   Commutation of $H_L$ with total magnetization and $H_L$ itself makes the
   boundary current vanish at cut $L$. Discrete integration by parts
   (`redistribute`) expresses the total current as $[H_L, P] + Z$ for any cut
   weight profile $f_x$ and local cut correctors $B_k$. Applying the scalar
   inequality $z^2 y^2 / (e^2 + y^2) \le (z - e w)^2 + y^2 w^2$ in the energy
   eigenbasis yields `finite_response`.
2. **Finite-temperature clustering and block variance.**
   Cutting a bond $k$ splits the half-Gibbs matrix $S = e^{-(\beta / 2) H}$ via
   a relative factor $R = e^{(\beta / 2) X} e^{-(\beta / 2) H}$ approximated
   exponentially well by local truncations $R_n$ without partial traces.
   Alternating between standard and sandwiched real bilinear pairings
   $\mathrm{Tr}(C^\top D Y S^2)$ and $\mathrm{Tr}(C^\top D S Y S)$ produces a
   uniform contraction step over $O(k^2)$ sites, proving exponential thermal
   clustering and the block-size-independent variance bound `thermal_variance`.
3. **Common probability-one thermodynamic limit.**
   Writing the bilateral Laplace transform of $N_L$ as a per-site double sum of
   imaginary-time evolved cut-current covariances (`evolve`), finite-range
   truncation plus thermal clustering yields a summable distance-decay bound.
   Applying the law of large numbers in $C(K, \mathbb{R})$ over compact
   parameter boxes $K = [-N_0, N_0]^4$ and intersecting countably many events
   avoids any uncountable intersection across $(\beta, u, v, t)$; uniform
   tightness from $t = \pm 1$ and uniqueness of bilateral Laplace transforms
   yield `thermodynamic_limit`.
4. **Frequency-ordered local diagonalization with tree-coded resonance avoidance.**
   For each finite block of length $m$ with normalized fields in $[-1, 1]$ and
   rescaled coupling $g / W \le \exp(-64 \lambda_0)$ ($\lambda_0 = \lambda / 64 \ge 64$),
   iterative Schrieffer–Wolff rotations eliminate off-diagonal terms at scales
   $\omega_k = (5/4)^k$. To handle denominator dependencies on long diagonal terms
   without assuming level-spacing laws, mixed inverse differences are expanded
   locally across endpoints, terms are pruned against an energy-weight budget,
   and failure trees are prefix-encoded in $[0, 1)$ with greedy pivot ordering
   so that single-coordinate slice bounds integrate sequentially. A multiscale
   avoidance lemma produces a measurable good-field event of probability at
   least $\exp(-a m)$ on which exact magnetization-preserving orthogonal
   rotations satisfy two-sided exponential quasi-locality at rate $b = 7 \lambda / 16$.
5. **Waiting-time polarizations and low-frequency upper bound.**
   Tiling a chain of length $L = n m$ by disjoint $m$-blocks, every good block
   supplies a local cut corrector $B_{k_i}$ with norm $O(m)$ and residual
   $O(m e^{-b m / 2})$ via two-sided quasi-local dephasing. Capped waiting times
   between good blocks satisfy almost-sure quadratic-load bounds along residue
   classes; substituting into `finite_response` and `thermal_variance`, sending
   $n \to \infty$ at fixed $m$, and then optimizing $m(y)$ yields
   $F_N(y) \le C_B y^s (1 - \log y)^{2 + \kappa}$ with $s > 1.99$, proving
   `transport_vanishes`.
6. **Resonant two-well pairs, spectral detection, and two-sided support.**
   To lower-bound the exact same measure $\widehat{M}$ on $(x - w, x + w)$,
   each resonant slot places two tunable field wells separated by distance $d$
   inside a positive-field background flanked by two independently diagonalized
   guard blocks. Solving the reduced two-row one-spin-wave difference equation
   tunes the level splitting into $[x - w / 4, x + w / 4]$ across a right-well
   interval of width $w / 8$, while left-well selection ensures a
   direction-uniform spin-energy dipole matrix element. Reciprocal-Lorentz
   spectral detection pays for out-of-window leakage using the already proved
   Lorentz upper bound, yielding the temperature-uniform positive-frequency
   bound (`compact_absorption`), the Mott-type bound (`transport`), and—via
   reflection symmetry of $\widehat{M}$ and shifted positive subwindows—the
   two-sided lower bound and $[-z, z] \subseteq \mathrm{supp}\thinspace \widehat{M}$.
7. **Time-integrated current and Einstein ratios.**
   Explicit complex phase integration over $[0, T]$ (handling $e = 0$ and
   $T = 0$ uniformly) and skew-symmetry of $A$ prove `integrated_response`.
   Weak convergence at fixed $T$ carries `accumulated` to $V_N(T)$, and the
   elementary kernel bound $T^2 \thinspace \mathrm{sinc}^2(T e / 2) \le 5 T^2 \thinspace \mathrm{lorentz}(T^{-1}, e)$
   turns `Insulating` into $V_N(T) / T \to 0$ and $V_M(T) / T \to 0$, closing
   `transport_bounds`.

### Where to find each step

* [`XXZ/Continuity.lean`](XXZ/Continuity.lean#L101) and
  [`XXZ/Variational.lean`](XXZ/Variational.lean#L137) establish boundary current
  vanishing, polarization redistribution, and the finite-box variational
  Lorentz inequality.
* [`XXZ/Mixing.lean`](XXZ/Mixing.lean#L18),
  [`XXZ/Contract.lean`](XXZ/Contract.lean#L29),
  [`XXZ/Restore.lean`](XXZ/Restore.lean#L131),
  [`XXZ/Boundary.lean`](XXZ/Boundary.lean#L130), and
  [`XXZ/Thermal.lean`](XXZ/Thermal.lean#L206) prove finite-temperature Gibbs
  clustering and `thermal_control`.
* [`XXZ/Evolution.lean`](XXZ/Evolution.lean#L16),
  [`XXZ/Tails.lean`](XXZ/Tails.lean#L113),
  [`XXZ/Sampling.lean`](XXZ/Sampling.lean#L130),
  [`XXZ/Laplace.lean`](XXZ/Laplace.lean#L182), and
  [`XXZ/Thermodynamic.lean`](XXZ/Thermodynamic.lean#L49) construct the common
  probability-one thermodynamic limit and bilateral exponential-moment
  convergence.
* [`XXZ/Avoidance.lean`](XXZ/Avoidance.lean#L194),
  [`XXZ/Slices.lean`](XXZ/Slices.lean#L179),
  [`XXZ/Hazards.lean`](XXZ/Hazards.lean#L215),
  [`XXZ/Allocation.lean`](XXZ/Allocation.lean#L191),
  [`XXZ/Promotion.lean`](XXZ/Promotion.lean#L208),
  [`XXZ/Stage.lean`](XXZ/Stage.lean#L187),
  [`XXZ/Update.lean`](XXZ/Update.lean#L84),
  [`XXZ/Confinement.lean`](XXZ/Confinement.lean#L60),
  [`XXZ/LimitBox.lean`](XXZ/LimitBox.lean#L66), and
  [`XXZ/Physical.lean`](XXZ/Physical.lean#L61) construct the frequency-ordered
  local diagonalizing rotations in physical units.
* [`XXZ/Leak.lean`](XXZ/Leak.lean#L257),
  [`XXZ/Runs.lean`](XXZ/Runs.lean#L59),
  [`XXZ/Weights.lean`](XXZ/Weights.lean#L26),
  [`XXZ/Expense.lean`](XXZ/Expense.lean#L93),
  [`XXZ/BulkBound.lean`](XXZ/BulkBound.lean#L95),
  [`XXZ/Scale.lean`](XXZ/Scale.lean#L78), and
  [`XXZ/Optics.lean`](XXZ/Optics.lean#L162) assemble the waiting-time upper
  bound and insulating criteria.
* [`XXZ/Band.lean`](XXZ/Band.lean#L88),
  [`XXZ/Listener.lean`](XXZ/Listener.lean#L99),
  [`XXZ/Population.lean`](XXZ/Population.lean#L70),
  [`XXZ/Seal.lean`](XXZ/Seal.lean#L46),
  [`XXZ/Spacing.lean`](XXZ/Spacing.lean#L115),
  [`XXZ/Overlap.lean`](XXZ/Overlap.lean#L76),
  [`XXZ/Feasible.lean`](XXZ/Feasible.lean#L47),
  [`XXZ/Absorption.lean`](XXZ/Absorption.lean#L47),
  [`XXZ/MatchedPair.lean`](XXZ/MatchedPair.lean#L51), and
  [`XXZ/Gapless.lean`](XXZ/Gapless.lean#L112) construct the resonant two-well
  pairs, reciprocal-Lorentz detection, and two-sided interval absorption.
* [`XXZ/TimeWindow.lean`](XXZ/TimeWindow.lean#L72) and
  [`XXZ/Einstein.lean`](XXZ/Einstein.lean#L60) prove the finite-volume
  time-integrated current identity and vanishing Einstein ratios.

See [docs/Proof.md](docs/Proof.md) for a complete, self-contained mathematical
guide covering all seven stages of the proof.

## Scope and background

To keep the formal claims transparent, the following questions lie outside the
scope of this repository:

* **Phase boundary and optimality of exponents:** the disorder threshold
  $W \ge g \exp(4096)$ and the constants $C_B, z, c_B$ are conservative
  existence witnesses rather than estimates of a critical disorder strength or
  the exact low-frequency Mott exponent.
* **Regularity of the optical measure:** the theorems control open-interval
  masses and Lorentz transforms of $N$ and $M$, without asserting absolute
  continuity, existence of a pointwise optical conductivity $\sigma(\omega)$,
  or absence of singular continuous components.
* **Zero temperature and full many-body localization:** all bounds hold at
  arbitrary finite $\beta \ge 0$ (uniformly on compact intervals $[0, B]$),
  without claiming $\beta \to \infty$ uniformity, infinite-time persistent
  local memory in the full Gibbs trace, or complete local integrals of motion
  on the infinite chain.

Background references consulted for context (none is assumed as an external
dependency):

* **R. Kubo (1957)**, *Statistical-Mechanical Theory of Irreversible Processes.
  I. General Theory and Simple Applications to Magnetic and Conduction
  Problems*, J. Phys. Soc. Jpn. **12**, 570–586
  ([DOI](https://doi.org/10.1143/JPSJ.12.570)): linear-response framework and
  the Kubo–Mori canonical correlation kernel.
* **N. F. Mott (1968)**, *Conduction in non-crystalline systems*, Philos. Mag.
  **17**, 1259–1268 ([DOI](https://doi.org/10.1080/14786436808223200)):
  resonant two-site pair picture of low-frequency AC absorption in localized
  insulators.
* **H. Araki (1969)**, *Gibbs states of a one dimensional quantum lattice*,
  Commun. Math. Phys. **14**, 120–157
  ([DOI](https://doi.org/10.1007/BF01645134)): finite-temperature clustering
  for one-dimensional quantum spin chains.
* **D. M. Basko, I. L. Aleiner, and B. L. Altshuler (2006)**,
  *Metal–insulator transition in a weakly interacting many-electron system with
  localized single-particle states*, Ann. Phys. **321**, 1126–1205
  ([DOI](https://doi.org/10.1016/j.aop.2005.11.014)): foundational physical
  theory of vanishing finite-temperature transport in strongly disordered
  interacting systems.
* **S. Gopalakrishnan, M. Müller, V. Khemani, M. Knap, E. Demler, and
  D. A. Huse (2015)**, *Low-frequency conductivity in many-body localized
  systems*, Phys. Rev. B **92**, 104202
  ([DOI](https://doi.org/10.1103/PhysRevB.92.104202)): physical analysis of
  low-frequency optical conductivity and resonant pairs in disordered spin
  chains.
* **J. Z. Imbrie (2016)**, *On Many-Body Localization for Quantum Spin Chains*,
  J. Stat. Phys. **163**, 998–1048
  ([DOI](https://doi.org/10.1007/s10955-016-1508-x),
  [arXiv:1403.7837](https://arxiv.org/abs/1403.7837)): iterative quasi-local
  diagonalization in one-dimensional disordered spin chains under a limited
  level-attraction assumption (no level-attraction hypothesis is assumed here).
* **W. De Roeck and F. Huveneers (2017)**, *Stability and instability towards
  delocalization in many-body localization systems*, Phys. Rev. B **95**,
  155129 ([DOI](https://doi.org/10.1103/PhysRevB.95.155129),
  [arXiv:1608.01815](https://arxiv.org/abs/1608.01815)): physical context on
  thermal-inclusion instability arguments; no bath or thermalization assumption
  enters any proof here.
* **D. A. Abanin, E. Altman, I. Bloch, and M. Serbyn (2019)**, *Colloquium:
  Many-body localization, thermalization, and entanglement*, Rev. Mod. Phys.
  **91**, 021001 ([DOI](https://doi.org/10.1103/RevModPhys.91.021001)): review
  of disordered interacting quantum spin chains.
* **W. De Roeck, F. Huveneers, B. Meeus, and O. A. Prośniak (2023)**,
  *Rigorous and simple results on very slow thermalization, or
  quasi-localization, of the disordered quantum chain*
  ([arXiv:2308.08462](https://arxiv.org/abs/2308.08462)): rigorous approximate
  conservation laws and slow relaxation in disordered spin chains.
* **W. De Roeck, L. Giacomin, F. Huveneers, and O. Prośniak (2025)**, *Absence
  of Normal Heat Conduction in Strongly Disordered Interacting Quantum Chains*
  ([arXiv:2408.04338v2](https://arxiv.org/abs/2408.04338v2)): proves absence of
  normal heat conduction in strongly disordered interacting chains via
  finite-box diagonalization; here the finite-box diagonalization, simultaneous
  thermodynamic-limit-first spin and energy transport vanishing (Drude, band,
  Abel, and Einstein limits), and gapless two-sided absorption with full support
  on $[-z, z]$ on the same limiting optical measure are all proved from scratch
  in Lean.

No external theorem or numerical estimate is assumed as an axiom: every formal
theorem above is proved directly in Lean 4 over the pinned Mathlib (the exact
rational checks in [`scripts/finite_checks.py`](scripts/finite_checks.py) are
independent convention checks rather than Lean inputs).

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the single-pass verification
and dual-kernel comparison scripts:

```sh
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` checks the SHA-256
fingerprints of all Lean sources and verification support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
invoking Lean. [`scripts/verify.sh`](scripts/verify.sh) audits package
metadata, the canonical Apache-2.0 license text, pinned dependency checkouts,
`module` headers, file-size and line-count limits, prohibited tokens, and
import-graph reachability; performs a single clean build of `Challenge` and
`Solution` from an empty `.lake/build` directory; checks
[`Axioms.lean`](Axioms.lean), seven independently restated theorems in a fresh
namespace, the downstream physical corollaries in
[`scripts/Downstream.lean`](scripts/Downstream.lean), and the exact rational
finite-chain checks in [`scripts/finite_checks.py`](scripts/finite_checks.py)
against [`docs/finite-checks.out`](docs/finite-checks.out); and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit every local kernel
declaration in `Solution` and compare all 48 model declarations body-for-body.
[`scripts/compare.sh`](scripts/compare.sh) validates the committed
[comparator.json](comparator.json) (which omits `external_kernels`, as required
for Palomar submission), writes a temporary configuration enabling
`con-ron --jobs=2 --verified`, and runs Lake Comparator so that both `con-ron`
and Lean's default kernel independently accept all seven targets. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory
usage, per-target dependency counts, platform details, and `PalomarSubmission`
static-check records.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The
standalone verification harness and local interface diagnostic were adapted
from the author's companion Apache-2.0 repositories
[`cubic-bose-hubbard-bec-lean`](https://github.com/takkyu2/cubic-bose-hubbard-bec-lean)
and [`mott-cycles-3d-lean`](https://github.com/takkyu2/mott-cycles-3d-lean),
with no proof or model module shared or imported. The checks recorded here
constitute a local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML so both YAML parsers and `scripts/check.py` read it
directly). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
