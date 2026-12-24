# Mathematical Proof Guide: Vanishing DC Spin and Energy Transport with Gapless Absorption in the Strongly Disordered One-Dimensional XXZ Chain

[Overview](../README.md) · [Independent specification](../Challenge.lean) ·
[Proofs](../Solution.lean) · [Verification](Verification.md) ·
[Downstream check](../scripts/Downstream.lean) ·
[Finite arithmetic check](../scripts/finite_checks.py)

This document provides a self-contained mathematical roadmap of the formal
proof of all seven public theorems in [`Solution.lean`](../Solution.lean)
(compared against [`Challenge.lean`](../Challenge.lean) via
[`comparator.json`](../comparator.json)). Every major step links directly to its
Lean 4.36.0 declaration in [`XXZ/`](../XXZ/).

## Quick navigation

| Stage | Key modules and declarations |
| --- | --- |
| 1. Finite-box currents and variational Lorentz bound | [`current_end`](../XXZ/Continuity.lean#L101), [`redistribute`](../XXZ/Continuity.lean#L123), [`polarization`](../XXZ/Continuity.lean#L137), [`variational`](../XXZ/Variational.lean#L137), [`trial_bound`](../XXZ/Variational.lean#L161) |
| 2. Finite-temperature clustering and block variance | [`Chain`](../XXZ/Mixing.lean#L18), [`recenter`](../XXZ/Contract.lean#L29), [`Blend.restore`](../XXZ/Restore.lean#L131), [`Chain.window`](../XXZ/Boundary.lean#L130), [`thermal_control`](../XXZ/Thermal.lean#L206) |
| 3. Common probability-one thermodynamic limit | [`evolve`](../XXZ/Evolution.lean#L16), [`kernel_decay`](../XXZ/Tails.lean#L113), [`representative_ae`](../XXZ/Sampling.lean#L130), [`LaplaceLimit.weak`](../XXZ/Laplace.lean#L182), [`common_data`](../XXZ/Thermodynamic.lean#L49) |
| 4. Frequency-ordered local diagonalization | [`avoidance`](../XXZ/Avoidance.lean#L194), [`catalogue_success`](../XXZ/Hazards.lean#L215), [`no_pruning`](../XXZ/Promotion.lean#L208), [`Stage.cancel`](../XXZ/Stage.lean#L187), [`Travel.confined`](../XXZ/Confinement.lean#L60), [`strong_box`](../XXZ/LimitBox.lean#L66), [`physical_box`](../XXZ/Physical.lean#L61) |
| 5. Waiting times, Lorentz upper bound, and insulation | [`make_cut`](../XXZ/Leak.lean#L257), [`typical_boxes`](../XXZ/Runs.lean#L59), [`Typical.prices`](../XXZ/Weights.lean#L26), [`finite_expense`](../XXZ/Expense.lean#L93), [`optimize`](../XXZ/Scale.lean#L78), [`dc_of_transform`](../XXZ/Optics.lean#L162) |
| 6. Resonant pairs, spectral detection, and two-sided support | [`Band.contraction`](../XXZ/Band.lean#L88), [`paid_reception`](../XXZ/Listener.lean#L99), [`local_population`](../XXZ/Population.lean#L70), [`seal_pair`](../XXZ/Seal.lean#L46), [`tuned`](../XXZ/Spacing.lean#L115), [`dipole_floor`](../XXZ/Overlap.lean#L76), [`choose_slot`](../XXZ/Feasible.lean#L47), [`compact_absorption`](../XXZ/Absorption.lean#L47), [`matched_pair`](../XXZ/MatchedPair.lean#L51), [`interval_absorption`](../XXZ/Gapless.lean#L112) |
| 7. Time-integrated current and Einstein ratios | [`phase_integral`](../XXZ/TimeWindow.lean#L18), [`integrated_spectrum`](../XXZ/TimeWindow.lean#L72), [`time_envelope`](../XXZ/Einstein.lean#L18), [`einstein`](../XXZ/Einstein.lean#L60), [`integrated_upper`](../XXZ/Einstein.lean#L72) |

Throughout this guide, we keep notation disjoint across stages:
$g = \lvert J \rvert / 2 + \lvert \Delta \rvert / 4$ denotes the coupling
scale (`XXZ.coupling`), $\lambda = \log(W / g)$ is the physical disorder
logarithm, $\lambda_0 = \lambda / 64$ is the stage-scale logarithm used in the
local diagonalization, $a = \exp(-\lambda / 512) = \exp(-\lambda_0 / 8)$ is the
geometric waiting cost (`XXZ.cost`), $b = 7 \lambda / 16 = 28 \lambda_0$ is the
quasi-local rotation decay rate (`XXZ.decay`), $\kappa = 2 a / (a + b)$ is the
low-frequency exponent defect (`XXZ.kappa`), and $s = 2 - 2 \kappa > 1.99$ is
the Lorentz upper-bound exponent (`XXZ.exponent`). For frequency stages
$k \in \mathbb{N}$ in Section 4, we write $\omega_k = (5 / 4)^k$ (`XXZ.wave`)
to distinguish stage scales from the dimensionless window half-width $w > 0$ in
Section 6.

---

## 1. Model, finite-box continuity, and variational Lorentz bound

### 1.1. Spin-1/2 chain, currents, and spectral measures

On the open chain $\lbrace 0, \dots, L - 1 \rbrace$ with computational basis
`Config L = Fin L → Bool` ($2^L$ states), the site spin operator
[`spin`](../Challenge.lean#L37) is diagonal with entries $\pm 1/2$, and the
nearest-neighbor bond across cut $k \in \lbrace 1, \dots, L - 1 \rbrace$ is
encoded by [`link`](../Challenge.lean#L45) via the spin-1/2 swap identity:

$$
h_{k - 1, k}
  = \frac{J}{2} \thinspace \mathrm{swap}_{k - 1, k}
    + (\Delta - J) S_{k - 1}^z S_k^z
    - \frac{J}{4} I
  = J \bigl(S_{k - 1}^x S_k^x + S_{k - 1}^y S_k^y\bigr)
    + \Delta S_{k - 1}^z S_k^z.
$$

The open-chain Hamiltonian is
$H_L = \sum_{x = 0}^{L - 1} (h_x S_x^z + \mathrm{link}_x)$
([`H`](../Challenge.lean#L51)), which is real symmetric
([`H_hermitian`](../Challenge.lean#L84)). For real probe coefficients
$(u, v) \in \mathbb{R}^2$, the site density [`density`](../Challenge.lean#L54)
is

$$
Q_x(u, v)
  = u S_x^z
    + v \left(h_x S_x^z + \frac{1}{2}\bigl(\mathrm{link}_x + \mathrm{link}_{x + 1}\bigr)\right),
$$

so that $\sum_{x = 0}^{L - 1} Q_x(u, v) = u M_L^z + v H_L$ commutes with $H_L$.
Working with real matrices throughout, [`liouv`](../Challenge.lean#L58) defines
$[A, B] = A B - B A$, [`current`](../Challenge.lean#L62) sets
$A_k = [H_L, \sum_{x < k} Q_x]$ (whose physical Hermitian counterpart is
$\mathrm{i} A_k$), and [`total`](../Challenge.lean#L65) sums
$A = \sum_{x = 0}^{L - 1} A_{x + 1}$.

Because $A_L = [H_L, u M_L^z + v H_L] = 0$
([`current_end`](../XXZ/Continuity.lean#L101)), summation by parts yields both
the exact polarization identity
$A = -[H_L, \sum_{x = 0}^{L - 1} x Q_x]$
([`polarization`](../XXZ/Continuity.lean#L137)) and the general redistribution
identity [`redistribute`](../XXZ/Continuity.lean#L123): for **any** real
sequence $f : \mathbb{N} \to \mathbb{R}$ (with no boundary restriction) and any
family of local cut correctors $B_k \in \mathrm{Op}\; L$, setting
$d_x = f_x + 1 - f_{x + 1}$ gives

$$
P = \sum_{x = 0}^{L - 1} \bigl(d_x B_{x + 1} - f_x Q_x\bigr),
\qquad
Z = \sum_{x = 0}^{L - 1} d_x \bigl(A_{x + 1} - [H_L, B_{x + 1}]\bigr),
\qquad
A = [H_L, P] + Z.
$$

### 1.2. Centered variational Lorentz inequality

Let $U_L$ (`basis`) and $E_i$ (`energies`) diagonalize $H_L$, with Gibbs weights
$p_i = e^{-\beta E_i} / \sum_j e^{-\beta E_j}$ (`gibbs`, reducing to $2^{-L}$
at $\beta = 0$). Writing $\widetilde{X} = U_L^\top X U_L$, the symmetrized
per-site spectral measure [`spectrum`](../Challenge.lean#L116) is
$N_L = L^{-1} \sum_{i, j} \tfrac{1}{2}(p_i + p_j) \widetilde A_{ij}^2\thinspace \delta_{E_i - E_j}$,
and the optical measure [`optical`](../Challenge.lean#L108) multiplies $N_L$ by
the bounded continuous Kubo–Mori kernel
$\mathrm{km}(\beta, e) = \tanh(\beta e / 2) / (\beta e / 2) \in (0, 1]$
(`km`, with $\mathrm{km}(\beta, 0) = 1$).

For any $y > 0$ and real numbers $e, z, \xi$, completing the square
$(e^2 + y^2) \xi - e z$ gives the elementary scalar bound
$z^2 y^2 / (e^2 + y^2) \le (z - e \xi)^2 + y^2 \xi^2$
(`scalar_price`). Because $`(U_L^\top [H_L, P] U_L)_{ij} = (E_i - E_j) \widetilde{P}_{ij}`$
and the Gibbs mean of any commutator vanishes
([`mean_liouv`](../XXZ/Variational.lean#L117)), summing over $(i, j)$ with the
symmetrized Gibbs weights and subtracting the Gibbs mean of $P$ on the diagonal
yields [`variational`](../XXZ/Variational.lean#L137):

$$
F_{N_L}(y)
  = \int_{\mathbb{R}} \frac{y^2}{e^2 + y^2}\thinspace dN_L(e)
  \le \frac{\mathrm{Var}_\beta(A - [H_L, P]) + y^2\thinspace \mathrm{Var}_\beta(P)}{L},
$$

for every real (not necessarily symmetric) matrix $P \in \mathrm{Op}\; L$.
Combining `current_end`, `polarization`, and `variational` proves
[`XXZ.finite_response`](../Solution.lean#L15), and substituting
`redistribute` yields [`trial_bound`](../XXZ/Variational.lean#L161):
$`F_{N_L}(y) \le (\mathrm{Var}_\beta(Z) + y^2 \mathrm{Var}_\beta(P)) / L`$.

---

## 2. Finite-temperature Gibbs clustering and block variance

To control $`\mathrm{Var}_\beta(P)`$ and $`\mathrm{Var}_\beta(Z)`$ uniformly over
chain length $L$, block width $m$, and inverse temperature $\beta \in [0, B]$
without invoking external clustering theorems or partial traces, the proof
works directly in the ambient matrix algebra $\mathrm{Op}\; L$ (with zero
Hamiltonian outside an active interval).

### 2.1. Local restoration of a severed bond

Fix $t = \beta / 2 \in [0, B / 2]$. Let $H$ be an interval Hamiltonian and $X$
the Hamiltonian obtained by severing a single bond across cut $k$. The relative
Gibbs factor $R = e^{t X} e^{-t H}$ and its inverse have operator norms bounded
uniformly in $L$ and $k$ by a constant $M \ge 1$ depending only on
$(J, \Delta, W, B)$. Let $R_n = e^{t X_n} e^{-t H_n}$ be the factor built from
the restricted Hamiltonians reaching $n + 1$ sites on each side of the cut
([`Chain`](../XXZ/Mixing.lean#L18)). Differentiating in $t$ shows that the
increment $d_n = R_n - R_{n - 1}$ is driven by $[H_n - H_{n - 1}, R_{n - 1}]$,
which simplifies to $[H_n - H_{n - 1}, d_{n - 1}]$ for $n \ge 2$ because outer
layers commute with $R_{n - 2}$. Duhamel integration gives
$\lVert d_n(t) \rVert \le e^{A(n + 1) t} (K t)^n / n!$, so summing over $n$
yields $\lVert R - R_n \rVert \le M \cdot 2^{-n}$ uniformly in $L$ and $k$
(and identically for $R^{-1}$).

### 2.2. Alternating bilinear contraction

Let $S = e^{-t H}$ be the half-Gibbs matrix and $S_0 = L_0 R_0$ the factorized
half-Gibbs matrix after severing cut $k$. For operators $C, D$ supported left
of the cut and a distant observable $Y$ with $\lVert Y \rVert \le 1$ supported
far to the right, define $Z(C, D) = \mathrm{Tr}(C^\top D S^2)$ and
$z = \tfrac{1}{2}(Z(C, C) + Z(D, D))$. Writing left insertions as $C^\top D$
handles non-symmetric and skew-symmetric operators such as currents without
introducing replica spaces. The induction alternates between two real pairings
([`Blend`](../XXZ/Pairing.lean#L21)):

$$
F_{\mathrm{std}}(C, D) = \mathrm{Tr}\bigl(C^\top D Y S^2\bigr),
\qquad
F_{\mathrm{sand}}(C, D) = \mathrm{Tr}\bigl(C^\top D S Y S\bigr).
$$

Assuming the opposite-sign pairing on the right half satisfies
$\lvert F_r - \tau Z_r \rvert \le \varepsilon z_r$ for all left insertions
(so the right expectation $\mu$ obeys $\lvert \mu - \tau \rvert \le \varepsilon$),
substituting $S = S_0 R = R^\top S_0$ and replacing $G = R R^\top$ by the local
Gram matrix $G_n = R_n R_n^\top$ incurs error $O(M^2 2^{-n}) z_0$ because $R_n$
commutes with $Y$ and switches the two pairing types upon cycling the trace.
Since $\delta I \le G_n \le M^2 I$ with $\delta = M^{-2}$, writing
$G_n = \delta I + T^\top T$ with local $T$ splits the proxy into a factorized
piece $\delta \mu Z_0$ and a shifted right-half pairing with new left
insertions $C' = T (D L_0)^\top$, $D' = T (C L_0)^\top$ extending $n + 1$ sites
past the cut. Recentering at $\tau' = (1 - \alpha) \tau + \alpha \mu$ with
$\alpha = \delta^2$ ([`recenter`](../XXZ/Contract.lean#L29)) contracts the
error to $(1 - \alpha) \varepsilon + O(M^4 2^{-n})$
([`Blend.restore`](../XXZ/Restore.lean#L131)).

Iterating $k$ steps (consuming $\mathrm{reach}(k) = k (k + 1) = O(k^2)$ sites,
with margin $j + 1$ at step $j + 1$) yields the contraction bound
$\varepsilon_k \le \min(1, C q^k)$ with $q = 1 - \alpha / 2 \in [1/2, 1)$
(where $\alpha = \delta^2 = M^{-4}$), giving both two-sided local window
replacement ([`Chain.window`](../XXZ/Boundary.lean#L130),
[`state_window`](../XXZ/Boundary.lean#L161)) and summable thermal covariance
decay ([`thermal_cov`](../XXZ/Thermal.lean#L65)). Summing over overlapping
blocks of width $m$ (each permitted one adjacent site on each side) establishes
[`thermal_control`](../XXZ/Thermal.lean#L206) and hence
[`XXZ.thermal_variance`](../Solution.lean#L31).

---

## 3. Common probability-one thermodynamic limit

For any $W > 0$ (without requiring $J \Delta \ne 0$ or strong disorder), let
`evolve H A t` denote $e^{t H} A e^{-t H}$
([`evolve`](../XXZ/Evolution.lean#L16)), whose $(i, j)$ entry in the energy
eigenbasis is $e^{t (E_i - E_j)} \widetilde{A}_{ij}$. Since the Gibbs mean of
the total current $A$ vanishes, the bilateral Laplace transform of $N_L$ at any
real $t \in \mathbb{R}$ expands into a double sum over cut pairs:

$$
\int_{\mathbb{R}} e^{t e}\thinspace dN_L(e)
  = \frac{1}{L} \sum_{x = 0}^{L - 1} \sum_{y = 0}^{L - 1}
      \mathrm{kernel}_L(x + 1, y + 1),
$$

where $`\mathrm{kernel}_L(k, \ell)`$ is the symmetrized Gibbs covariance of
`evolve H (A_k) t` and $A_\ell$.

1. **Local imaginary-time approximation.** Retaining $n + 3$ sites on each side
   of cut $k$ ([`core`](../XXZ/Evolution.lean#L82)) and writing $Y_n$ for the
   local Hamiltonian and $X_n = Y_n - Y_0$ (which commutes with $A_k$), the
   same layered Duhamel series as in Section 2.1 approximates `evolve H A_k t`
   uniformly in $L$ with error $C(t) 2^{-n}$—requiring no analytic continuation
   to real time.
2. **Summable distance decay and finite-window comparison.** At distance $d$,
   choosing $n = \max(0, \lfloor \sqrt{d} \rfloor - 3)$ combines the truncation
   bound with `thermal_cov` to obtain a $d$-summable upper bound
   ([`kernel_decay`](../XXZ/Tails.lean#L113)), while adding a buffer outside
   both cuts applies `state_window` to match the local finite-box trace
   ([`kernel_window`](../XXZ/Tails.lean#L150)).
3. **Countable compact uniform strong law.** Each local approximation
   [`reading`](../XXZ/Sampling.lean#L25) uses matrix exponentials and strictly
   positive partition functions, so it is continuous in $(\beta, u, v, t)$
   without requiring a continuous choice of eigenbasis. Applying the strong law
   of large numbers in the Banach space $C(K, \mathbb{R})$ on compact boxes
   $K = [-N_0, N_0]^4$ along disjoint residue classes of starting positions and
   intersecting over countably many integer tuples $(m, k, l, n, N_0)$ ($m > 0$)
   yields a single probability-one disorder event
   ([`representative_ae`](../XXZ/Sampling.lean#L130)) on which every bilateral
   Laplace transform converges for all $\beta \ge 0$, all $(u, v) \in \mathbb{R}^2$,
   and all $t \in \mathbb{R}$ simultaneously.
4. **Tightness and Laplace uniqueness.** Uniform exponential-moment bounds at
   $t = \pm 1$ yield Prokhorov tightness, bounds at $2 t$ control exponential
   truncation, and uniqueness of bilateral Laplace transforms selects a unique
   deterministic finite measure $N(\beta, u, v)$
   ([`LaplaceLimit.weak`](../XXZ/Laplace.lean#L182)). Multiplying by the
   bounded continuous weight `km β` transfers weak convergence to `optical`,
   proving [`common_data`](../XXZ/Thermodynamic.lean#L49) and
   [`XXZ.thermodynamic_limit`](../Solution.lean#L51).

---

## 4. Frequency-ordered local diagonalization

To construct good local diagonalizing rotations unconditionally for
$W \ge g \exp(4096)$, normalize all fields to $x_i = h_i / W \in [-1, 1]$ so
that the rescaled coupling obeys $g / W \le \exp(-64 \lambda_0)$ with
$\lambda_0 = \lambda / 64 \ge 64$, and each coordinate law satisfies the
density bound `Thin (μ i) 2` ($\mu_i([c - r, c + r]) \le 2 r$ for $r \ge 0$,
[`Thin`](../XXZ/Slices.lean#L61)).

### 4.1. Multiscale avoidance and tree-coded resonance hazards

* **Avoidance on subintervals.** In a fixed box of length $m$, if every bad
  subinterval event of length $\ell$ is measurable, depends only on the
  coordinates in that subinterval, and has probability at most
  $2 a e^{-2 \ell}$ ($0 \le a \le 1/2$), then avoiding all bad events
  simultaneously has probability at least $\exp(-a m)$
  ([`avoidance`](../XXZ/Avoidance.lean#L194)).
* **Sequential Fubini slicing.** A resonance mark (`Mark m`) records a
  measurable energy-difference function $d$, its coordinate support, and a
  single pivot coordinate on which $d$ is inverse-Lipschitz. Whenever an
  ordered list of marks keeps each pivot outside all later supports, iterated
  Fubini integration ([`pivot_step`](../XXZ/Slices.lean#L97),
  [`Mark.probability`](../XXZ/Slices.lean#L179)) bounds the joint probability
  by the product of single-mark bounds $16 e^{-\lambda_0 \omega}$.
* **Kraft prefix coding and allotment spill.** Stage scales grow geometrically
  as $\omega_k = (5 / 4)^k$ ([`wave`](../XXZ/Hazards.lean#L31)). Short
  intervals are controlled directly by union bounds; long multi-stage resonance
  histories are encoded as prefix-free subintervals of $[0, 1)$
  ([`Packet`](../XXZ/Packets.lean#L16)) whose children inherit parent bond
  allotments from left to right ([`distribute`](../XXZ/Allocation.lean#L47)).
  Bounding boundary spill ([`spill_bound`](../XXZ/Allocation.lean#L191)) and
  greedily ordering surviving unary marks from largest stage downward
  ([`greedy`](../XXZ/Selection.lean#L110)) controls total reference weight by
  a linear fund $60 N - 3 U - \tfrac{2}{5} T$ ([`Stamp`](../XXZ/Ledger.lean#L16),
  [`Ledger`](../XXZ/Ledger.lean#L63)), proving that a single measurable event
  of probability at least $\exp(-e^{-\lambda_0 / 8} m)$ excludes all pruning
  failures across all stages simultaneously
  ([`catalogue_success`](../XXZ/Hazards.lean#L215),
  [`no_pruning`](../XXZ/Promotion.lean#L208)).

### 4.2. Iterative Schrieffer–Wolff rotations and quasi-local spreading

* **Global Lipschitz inverses and endpoint expansions.** Off-diagonal matrix
  units (`Tile`) are multiplied by globally defined Lipschitz inverse extensions
  `safeInv` that agree with $1 / u$ whenever $d > 0$ and $d \lvert u \rvert \ge 1/2$.
  Mixed inverse differences over four endpoints decompose into a single
  two-endpoint term plus increments ([`second_diff`](../XXZ/Differences.lean#L33)),
  and diagonal differences on enlarged intervals require only one exterior spin
  projection pattern ([`attach_entry`](../XXZ/Padding.lean#L224)).
* **Stage cancellation and norm limits.** At stage $k$, the real skew-symmetric
  generator `skewOp` commutes with total magnetization and cancels the fast
  off-diagonal Hamiltonian to first order ([`Stage.cancel`](../XXZ/Stage.lean#L187)).
  Adjoint series expansion truncated at arbitrary degree $N$ propagates the
  weighted operator norm and resonance schedule to stage $k + 1$
  ([`Update.step`](../XXZ/Update.lean#L84),
  [`step_matrix`](../XXZ/Update.lean#L99)), with explicit truncation and
  residual bounds ([`residual_bound`](../XXZ/Remainder.lean#L58),
  [`truncation`](../XXZ/Remainder.lean#L91)).
* **Two-sided quasi-local spreading.** Comparing the full rotation against a
  restricted flow supported within radius $n$ of an observable yields
  exponentially localized spreading at rate $b = 28 \lambda_0 = 7 \lambda / 16$
  ([`Travel.confined`](../XXZ/Confinement.lean#L60),
  [`CloseLocal`](../XXZ/Confinement.lean#L69)), which passes to subsequential
  norm limits on a $\limsup$ of high-precision events
  ([`frequent_events`](../XXZ/Frequent.lean#L17)). Pulling back from normalized
  fields to physical units establishes exact magnetization-preserving orthogonal
  diagonalizers with two-sided spreading on each isolated block
  ([`strong_box`](../XXZ/LimitBox.lean#L66),
  [`physical_box`](../XXZ/Physical.lean#L61),
  [`strong_diagonalization`](../XXZ/Physical.lean#L76)).

---

## 5. Waiting times, low-frequency upper bound, and insulation

Fix a block length $m \ge 10$ and tile a chain of length $L = n m$ by disjoint
blocks $[i m, (i + 1) m)$.

**1. Local cut correctors.** Inside every good block $i$, writing $Q_l$ and
$Q_r$ for the left and right half-block charge sums (whose sum is conserved by
the isolated block Hamiltonian), setting $B_{k_i}$ at the midpoint
$k_i = i m + \lfloor m / 2 \rfloor$ to the off-diagonal part of $Q_l$ in the
rotated basis cancels the internal cut current up to exterior boundary
commutators ([`corrected_cut`](../XXZ/Continuity.lean#L144)). Two-sided
quasi-local dephasing ([`dephase_edge`](../XXZ/Spread.lean#L58)) gives
$\lVert B_{k_i} \rVert \le C m$ and
$\lVert A_{k_i} - [H_L, B_{k_i}] \rVert \le C m e^{-b m / 2}$, while bad
blocks set $B_{k_i} = 0$ with $O(1)$ residual
([`make_cut`](../XXZ/Leak.lean#L257)).

**2. Capped waiting times.** Let $I_i(r)$ indicate $r$ consecutive bad blocks
starting at $i$. For any cutoff $R \in \mathbb{N}$, define the capped waiting
time $T_i = \sum_{r = 0}^R I_i(r)$ (`waitLen`) and cut load
$D_i = 1 + T_{i + 1} - T_i$ (`cutLoad`). Telescoping bounds
$\sum_{i = 0}^{n - 1} D_i^2 \le n + 2 \sum_{i = 0}^n T_i + (R + 1)^2$
([`load_sum`](../XXZ/Weights.lean#L15)). Because each block succeeds
independently with probability $p \ge e^{-a m}$, choosing $R$ so that
$(1 - p)^{R + 1} < e^{-b m}$ gives an almost-sure event
([`typical_boxes`](../XXZ/Runs.lean#L59)) on which eventually
$\sum T_i^2 \le 6 n / p^2$, $\sum D_i^2 \le 10 n / p$, and
$\sum I_i(R + 1) \le n e^{-b m}$ ([`Typical.prices`](../XXZ/Weights.lean#L26)).

**3. Thermodynamic limit first, then frequency optimization.** Inserting the
piecewise-linear age function [`forward`](../XXZ/Weights.lean#L66) into
`trial_bound` and applying `thermal_control` yields
[`finite_expense`](../XXZ/Expense.lean#L93):

$$
F_{N_{n m}}(y)
  \le \left(24 + \frac{20}{a}\right) D_B C^2
      \Bigl(y^2 m^2 e^{2 a m} + m^3 e^{-(b - a) m}\Bigr).
$$

Taking $n \to \infty$ along $L = n m$ at fixed $m$ transfers the bound to the
already constructed deterministic limit $N(\beta, u, v)$ uniformly over
$\beta \in [0, B]$, $u^2 + v^2 = 1$, and $y > 0$
([`upper_of_local`](../XXZ/BulkBound.lean#L95)). For $0 < y \le 1/2$, writing
$X = 1 - \log y$ and selecting $m = \lceil (2 X + \log X) / (a + b) \rceil + 10$
([`optimize`](../XXZ/Scale.lean#L78)) balances both terms at
$C_B y^s X^{2 + \kappa}$ with $s = 2 - 2 \kappa > 1.99$
([`strong_exponent`](../XXZ/Scale.lean#L40)). Since $s > 1$,
$F_N(y) / y \to 0$ as $y \downarrow 0$; because $0 < \mathrm{km}(\beta, e) \le 1$
([`optical_le`](../XXZ/Optics.lean#L68)) and
$\mu([-y, y]) \le 2 F_\mu(y)$ ([`band_bound`](../XXZ/Optics.lean#L135)), both
$N$ and $M$ satisfy `Insulating`
([`dc_of_transform`](../XXZ/Optics.lean#L162),
[`optical_dc`](../XXZ/Optics.lean#L188)), proving
[`transport_upper`](../XXZ/Physical.lean#L88) and
[`XXZ.transport_vanishes`](../Solution.lean#L65).

---

## 6. Resonant pairs, reciprocal-Lorentz detection, and two-sided support

To prove that the **exact same** deterministic measure $\widehat{M}$ gives
strictly positive mass to every open window $(x - w, x + w)$ near zero, the
proof pairs a spectral detection lemma with a microscopic two-well construction
in the full interacting chain.

### 6.1. Reciprocal-Lorentz spectral detection

Suppose disjoint slots of length $m$ succeed with probability at least $2 P m$,
and on each successful slot (for any bounded exterior fields) there exists a
local real transition operator $X$ ($\lVert X \rVert \le 1$, variance at most
$Q \ge q > 0$) with approximate frequency $\omega = W x + (w_{\mathrm{phys}} / 2) \theta$
($\lvert \theta \rvert \le 1$), residual
$\lVert [H_L, X] - \omega X \rVert \le \delta$, covariance at least $y_{\mathrm{sig}} Q$
with the rescaled total current, and exterior covariance bounded by
$Q^2 \lVert A \rVert$ ([`Often`](../XXZ/Resonances.lean#L104)).

Because different successful slots have slightly different detunings $\theta_i$,
the proof multiplies each slot's coefficient by its own detuning and contracts
the off-window weighted sum ([`Band.contraction`](../XXZ/Band.lean#L88)).
Weighting the off-window complement by the reciprocal Lorentz kernel
$1 / \mathrm{lorentz}(W x, e)$ ([`penalized`](../XXZ/LorentzTest.lean#L23))
pays for out-of-window leakage using the already proved Lorentz upper bound
$F_N \le C x^{19 / 10}$ ([`uniform_F_on`](../XXZ/Response.lean#L55)), rather
than the $O(1)$ total current variance. Completing the square and invoking the
strong law for successful-slot frequencies on the fixed deterministic limit $N$
(note that a typical sample may be chosen per window because $N$ is already
deterministic) yields [`paid_reception`](../XXZ/Listener.lean#L99): whenever
$16 C \cdot 20 D \delta^2 / w_{\mathrm{phys}}^2 \le y_{\mathrm{sig}}^2 q^2 P$,
the rescaled optical measure satisfies
$\widehat{M}((x - w, x + w)) \ge r_{\mathrm{km}} y_{\mathrm{sig}}^2 q P / (2 R_{\mathrm{cov}})$,
where $r_{\mathrm{km}} > 0$ is a uniform lower bound on $\mathrm{km}(\beta, e)$
for $\lvert e \rvert \le 2 W$ and $R_{\mathrm{cov}}$ bounds the summable
thermal-correlation row sum.

### 6.2. Sealed guards, local vacuum population, and one-spin-wave doublets

Each slot of length $m = 20 k + d + 11$ ([`Layout`](../XXZ/GuardLayout.lean#L20))
places two single-site thermal buffers, two guard intervals of length
$g_0 = 10 k + 4$, and two tunable wells at distance $d$ inside a positive
normalized background $h_i / W \in [1/20, 1]$:

1. **Thermal vacuum population.** Inside any interval where all fields except
   at most two wells satisfy $h_i \ge 4 g$, a maximal-amplitude eigenvector
   estimate bounds every eigenvalue below by the all-down energy minus $6 W$
   ([`energy_floor`](../XXZ/GroundCost.lean#L125)), giving a Gibbs vacuum weight
   at least $c_{\mathrm{cold}}(\beta) / 2^m$ uniformly in arbitrary bounded
   exterior fields ([`local_population`](../XXZ/Population.lean#L70)).
2. **Sealed guard projector.** Using two independently diagonalized guard
   boxes from `strong_box`, [`seal_pair`](../XXZ/Seal.lean#L46) constructs a
   symmetric contraction $P$ commuting with each sub-interval Hamiltonian,
   fixing the all-down vacuum, approximating the interior vacuum projector $V$
   within $2 \varepsilon$, and obeying $\lVert [H_L, P] \rVert \le 18 g \varepsilon$
   with $\varepsilon = e^{-b (n + 1)}$ and $n = 4 k - 1$.
3. **One-spin-wave operators and dipole elements.** Acting on the sealed vacuum
   with single-spin flips $C(f) = \sum f_i F_i$ maps the full interacting
   Hamiltonian exactly onto a tridiagonal one-particle operator
   $[H_L, F_i] V = (h_i - \Delta) F_i V + (J / 2)(F_{i - 1} + F_{i + 1}) V$
   ([`H_pulse`](../XXZ/Activity.lean#L25)), producing approximate creation
   operators $A(f) = C(f) V P$ (`Mode`) whose transition operator
   $X = A(f_1) A(f_2)^\top$ has exact polarization matrix element proportional
   to $(u + v (E_1 + E_2) / 2) \sum_i (c - i) f_{1, i} f_{2, i}$
   ([`create_panel`](../XXZ/Emission.lean#L42)) with slot-uniform exterior
   discrepancy bound ([`panel_error`](../XXZ/PanelError.lean#L113)).
4. **Two-well tuning and measurable event probability.** Choosing $d \ge 8$ as
   the smallest integer with $t_{\mathrm{hop}}^d \le x / 256$, where
   $t_{\mathrm{hop}} = \lvert J \rvert / (2 W)$, reduces the difference equation
   to two scalar rows ([`Doublet`](../XXZ/Doublet.lean#L56)). Picking the left
   well near $-0.993$ or $-0.973$ ensures
   $\lvert u + v (E_1 + E_2) / 2 \rvert \ge 1 / 500$ uniformly over all
   $u^2 + v^2 = 1$, while tuning the right well across an interval of width
   $w / 8$ keeps the level splitting within $w / 4$ of $x$
   ([`tuned`](../XXZ/Spacing.lean#L115),
   [`successful_interval`](../XXZ/PairInterval.lean#L47)) and gives a uniform
   dipole lower bound $\ge t_{\mathrm{hop}} 2^{-d} / 3072$
   ([`dipole_floor`](../XXZ/Overlap.lean#L76)). Compact projection proves
   measurability of the successful field set without measurable eigenvector
   selection ([`observed_measurable`](../XXZ/Observed.lean#L97)), and
   single-coordinate resampling yields probability at least
   $(w / 16000)(19 / 40)^m e^{-2 a g_0}$ ([`frequent`](../XXZ/Chance.lean#L66)).

### 6.3. Temperature-uniform bounds and two-sided support around zero

Selecting $k = \lceil -\log(w) / \lambda \rceil + K_B$
([`choose_slot`](../XXZ/Feasible.lean#L47),
[`uniform_large`](../XXZ/UniformSlot.lean#L32)) ensures all leakage and
probability conditions hold simultaneously for all $\beta \in [0, B]$ (using
monotonicity of the thermal clustering factor $M(\beta)$ on $[0, B]$), giving
[`compact_absorption`](../XXZ/Absorption.lean#L47):

$$
\widehat{M}\bigl((x - w, x + w)\bigr)
  \ge c_B\thinspace w^{1 + 32.5 / \lambda} x^2
\qquad
\bigl(0 < x < x_0,\; 0 < w \le x / 4\bigr),
$$

with $x_0 > 0$ independent of $\beta$. Absorbing
$x^{2 / \lambda} (\log(1 / x))^2 \le \lambda^2$ via $s_0 \le e^{s_0}$
([`centre_loss`](../XXZ/MatchedPair.lean#L20)) yields `Lower`
([`matched_pair`](../XXZ/MatchedPair.lean#L51)) and closes
[`XXZ.transport`](../Solution.lean#L92).

Finally, skew-symmetry of the real current matrix and evenness of `km` make the
limiting optical measure $\widehat{M}$ reflection-invariant
([`scaled_even`](../XXZ/SymmetricBands.lean#L54)). Setting $z = x_0 / 2$, for
any $\lvert x \rvert \le z$ and $0 < w \le z$, the shifted positive subwindow
centered at $\lvert x \rvert + w / 2$ of half-width $w / 8$ lies inside
$(\lvert x \rvert - w, \lvert x \rvert + w)$ and satisfies
$(\lvert x \rvert + w / 2)^2 \ge (x^2 + w^2) / 4$. Applying
`compact_absorption` and reflection proves
[`widen`](../XXZ/Gapless.lean#L33) and
[`interval_absorption`](../XXZ/Gapless.lean#L112):

$$
\widehat{M}\bigl((x - w, x + w)\bigr)
  \ge c_B'\thinspace w^{1 + 32.5 / \lambda} \bigl(x^2 + w^2\bigr),
\qquad
[-z, z] \subseteq \mathrm{supp}\thinspace \widehat{M},
$$

together with `Insulating` for $\widehat{M}$ itself
([`scaled_dc`](../XXZ/Gapless.lean#L85)).

---

## 7. Time-integrated current and Einstein ratios

For any finite chain and any real observation time $T \in \mathbb{R}$, direct
complex integration gives

$$
\int_0^T e^{\mathrm{i} e t}\thinspace dt
  = e^{\mathrm{i} T e / 2}\thinspace T\thinspace \mathrm{sinc}(T e / 2)
$$

including $e = 0$ and $T = 0$ ([`phase_integral`](../XXZ/TimeWindow.lean#L18)),
so the squared modulus of the integrated Hermitian current matrix entry
$\mathrm{i} \widetilde A_{ij}$ equals
$\widetilde A_{ij}^2 \thinspace \mathrm{timeKernel}(T, E_i - E_j)$
([`pulse_square`](../XXZ/TimeWindow.lean#L39)). Because $\widetilde{A}$ is real
skew-symmetric (in particular its diagonal vanishes, requiring no mean
subtraction) and `timeKernel` is even in $e$, symmetrizing $(i, j)$ turns
one-sided Gibbs weights $p_i$ into $(p_i + p_j) / 2$ without any non-degeneracy
hypothesis, proving [`integrated_spectrum`](../XXZ/TimeWindow.lean#L72) and
[`XXZ.integrated_response`](../Solution.lean#L97).

At each fixed $T \in \mathbb{R}$, `timeKernel T` is bounded and continuous
($0 \le \mathrm{timeKernel}(T, e) \le T^2$), so weak convergence on the common
probability-one event implies `accumulated` $\to V_N(T)$ and
`spread (optical ...)` $\to V_M(T)$
([`fixed_time_limit`](../XXZ/TimeWindow.lean#L55)). Combining
$\mathrm{timeKernel}(T, e) \cdot e^2 \le 4$ with
$\mathrm{timeKernel}(T, e) \le T^2$ yields
$\mathrm{timeKernel}(T, e) \le 5 T^2 \thinspace \mathrm{lorentz}(T^{-1}, e)$
for all $T > 0$ ([`time_envelope`](../XXZ/Einstein.lean#L18)), hence

$$
V_M(T) \le V_N(T) \le 5 T^2 F_N(1 / T),
\qquad
\frac{V_N(T)}{T} \le 5 \int_{\mathbb{R}} \frac{T^{-1}}{e^2 + T^{-2}}\thinspace dN(e) \longrightarrow 0
\qquad (T \to \infty)
$$

from the Abel DC clause of `Insulating`
([`einstein`](../XXZ/Einstein.lean#L60),
[`integrated_upper`](../XXZ/Einstein.lean#L72)). Assembling `common_data`,
`upper_of_diagonalization`, `matched_pair`, `integrated_response`,
`integrated_upper`, and `interval_absorption` proves the flagship theorem
[`XXZ.transport_bounds`](../Solution.lean#L107).
