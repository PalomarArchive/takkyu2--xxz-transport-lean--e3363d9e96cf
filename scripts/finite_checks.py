#!/usr/bin/env python3
"""Independent exact rational arithmetic checks of the open XXZ chain model."""

from fractions import Fraction
import math


def configs(L):
    """All 2^L spin basis configurations as tuples of booleans (True = +1/2)."""
    return [tuple(bool((m >> x) & 1) for x in range(L)) for m in range(1 << L)]


def zval(s, x):
    if 0 <= x < len(s):
        return Fraction(1, 2) if s[x] else Fraction(-1, 2)
    return Fraction(0)


def zero_mat(n):
    return [[Fraction(0)] * n for _ in range(n)]


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(c, A):
    n = len(A)
    return [[c * A[i][j] for j in range(n)] for i in range(n)]


def mat_mul(A, B):
    n = len(A)
    out = zero_mat(n)
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik:
                for j in range(n):
                    bkj = B[k][j]
                    if bkj:
                        out[i][j] += aik * bkj
    return out


def mat_transpose(A):
    n = len(A)
    return [[A[j][i] for j in range(n)] for i in range(n)]


def liouv(A, B):
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def spin_op(L, x):
    cfgs = configs(L)
    n = len(cfgs)
    M = zero_mat(n)
    for i, s in enumerate(cfgs):
        M[i][i] = zval(s, x)
    return M


def link_swap_form(L, J, Delta, k):
    """Exact definition of XXZ.link using the spin-1/2 swap identity."""
    cfgs = configs(L)
    idx = {s: i for i, s in enumerate(cfgs)}
    n = len(cfgs)
    M = zero_mat(n)
    if not (0 < k < L):
        return M
    for i, s in enumerate(cfgs):
        t = list(s)
        t[k - 1], t[k] = t[k], t[k - 1]
        M[i][idx[tuple(t)]] += J / 2
        M[i][i] += (Delta - J) * zval(s, k - 1) * zval(s, k) - J / 4
    return M


def link_pauli_form(L, J, Delta, k):
    """Direct spin-1/2 expression J (S^+_{k-1} S^-_k + S^-_{k-1} S^+_k) / 2 + Delta S^z_{k-1} S^z_k."""
    cfgs = configs(L)
    idx = {s: i for i, s in enumerate(cfgs)}
    n = len(cfgs)
    M = zero_mat(n)
    if not (0 < k < L):
        return M
    for i, s in enumerate(cfgs):
        M[i][i] += Delta * zval(s, k - 1) * zval(s, k)
        if s[k - 1] != s[k]:
            t = list(s)
            t[k - 1], t[k] = t[k], t[k - 1]
            M[i][idx[tuple(t)]] += J / 2
    return M


def hamiltonian(L, J, Delta, h):
    n = 1 << L
    H = zero_mat(n)
    for x in range(L):
        H = mat_add(H, mat_add(mat_scale(h[x], spin_op(L, x)), link_swap_form(L, J, Delta, x)))
    return H


def density(L, J, Delta, h, u, v, x):
    term_s = mat_scale(u, spin_op(L, x))
    bonds = mat_scale(
        Fraction(1, 2),
        mat_add(link_swap_form(L, J, Delta, x), link_swap_form(L, J, Delta, x + 1)),
    )
    term_e = mat_scale(v, mat_add(mat_scale(h[x], spin_op(L, x)), bonds))
    return mat_add(term_s, term_e)


def frobenius_sq(A):
    return sum(v * v for row in A for v in row)


def main():
    J = Fraction(1)
    Delta = Fraction(3, 4)
    fields = [Fraction(1, 2), Fraction(-1, 3), Fraction(5, 7), Fraction(-2, 5)]
    probes = [
        ("spin", Fraction(1), Fraction(0)),
        ("energy", Fraction(0), Fraction(1)),
        ("mixed", Fraction(3, 5), Fraction(4, 5)),
    ]

    for L in (2, 3, 4):
        n = 1 << L
        h = fields[:L]
        for k in range(L + 1):
            assert link_swap_form(L, J, Delta, k) == link_pauli_form(L, J, Delta, k)
        H = hamiltonian(L, J, Delta, h)
        assert H == mat_transpose(H)
        total_sz = zero_mat(n)
        for x in range(L):
            total_sz = mat_add(total_sz, spin_op(L, x))
        assert liouv(H, total_sz) == zero_mat(n)

        for label, u, v in probes:
            qs = [density(L, J, Delta, h, u, v, x) for x in range(L)]
            prefix = zero_mat(n)
            tot = zero_mat(n)
            dipole = zero_mat(n)
            for x in range(L):
                prefix = mat_add(prefix, qs[x])
                cur = liouv(H, prefix)
                tot = mat_add(tot, cur)
                dipole = mat_add(dipole, mat_scale(Fraction(x), qs[x]))
            assert liouv(H, prefix) == zero_mat(n)  # current L = 0
            assert tot == mat_scale(Fraction(-1), liouv(H, dipole))  # polarization identity
            assert mat_transpose(tot) == mat_scale(Fraction(-1), tot)  # real skew-symmetric
            # Infinite-temperature (beta = 0) per-site spectral total mass = Tr(A^T A) / (L * 2^L)
            mass = frobenius_sq(tot) / (L * n)
            print(f"L={L} {label}: swap=pauli, current_end=0, polarization=ok, skew=ok, beta0_mass={mass}")

    # Variational scalar inequality at optimal w = e z / (e^2 + y^2)
    for y in (Fraction(1, 2), Fraction(1, 10)):
        for e in (Fraction(0), Fraction(1, 3), Fraction(-7, 5)):
            for z in (Fraction(2), Fraction(-3, 4)):
                w_opt = e * z / (e * e + y * y)
                lhs = z * z * (y * y / (e * e + y * y))
                rhs = (z - e * w_opt) ** 2 + y * y * w_opt * w_opt
                assert lhs == rhs
    print("variational_scalar_equality: ok")

    # Strong-disorder exponent bound at lambda = 4096 (using exp(-8) < 1/2980)
    lam = 4096
    a_upper = Fraction(1, 2980)
    b_exact = Fraction(7 * lam, 16)
    assert b_exact == 1792
    kappa_upper = 2 * a_upper / (a_upper + b_exact)
    s_lower = 2 - 2 * kappa_upper
    assert s_lower > Fraction(199, 100)
    assert math.exp(-8) < float(a_upper)
    print(f"strong_exponent_at_4096: b={b_exact}, s_lower={s_lower} > 199/100")


if __name__ == "__main__":
    main()
