"""Reproduce the weight calculations in Section 3.1 using exact arithmetic."""

from math import prod

import sympy as sp

R = sp.Rational
A = (1, 2, 3, 1)
TAU = (-R(1, 4), 0, 0, R(1, 2))
x, y, z, s, u, v = sp.symbols("x y z s u v")
SQUARES = tuple((x + t * y) ** 2 for t in TAU)


def check(condition, description):
    if not condition:
        raise AssertionError(description)


def integral(f, variable, lo=-1, hi=1):
    """Integrate a polynomial term by term, allowing polynomial endpoints."""
    return sum(
        c * (hi ** (k + 1) - lo ** (k + 1)) / (k + 1)
        for (k,), c in sp.Poly(f, variable).terms()
    )


def omit(factors, i):
    return prod(f for j, f in enumerate(factors) if j != i)


def check_limit():
    """Recover the two moment rows, the weights and the limiting forms."""
    factors = [1 - a**2 * z**2 for a in A]

    def moment(i, j):
        return integral(z**2 * (1 - z) ** j * omit(factors, i), z, 0, 1)

    matrix = sp.Matrix([
        [1] * 4,
        [moment(i, 1) for i in range(4)],
        [moment(i, 2) for i in range(4)],
        TAU,
    ])
    det = matrix.det()
    check(det == -R(16, 24255), "(3.8) determinant")
    weights = tuple(matrix.inv() * sp.Matrix([6, 0, 0, 0]))
    check(weights == (R(19, 24), R(49, 20), R(189, 80), R(19, 48)), "(3.5) weights")
    print("Limiting matrix (3.8)")
    for row in matrix.tolist():
        print("  ", row)
    print("determinant =", det)
    print("weights =", weights)

    h = sp.expand(3 + sum(
        w * (square - (1 + t**2) * R(1, 3))
        for w, square, t in zip(weights, SQUARES, TAU)
    ))
    check(h == 6*x**2 + R(19, 128)*y**2 + R(365, 384), "limiting density")
    quadratic = sp.expand(sum(a**2 * square for a, square in zip(A, SQUARES)))
    check(quadratic == 15*x**2 + x*y/2 + 5*y**2/16, "quadratic part of 1 - p after scaling")
    kernel_x = x**2 * (1 - x**2) / 2
    kernel_y = 1 - y**2 - R(19, 1536) * (1 - y**2)**2
    residual = h + sp.diff(kernel_x, x, 2) + sp.diff(kernel_y, y, 2)
    check(sp.expand(residual) == 0, "(3.9) interior differential identity")
    form = sp.expand(4 * (u**2 + v**2) - integral(h.subs(x, 0) * (u*y + v)**2, y))
    check(form == R(2381, 720)*u**2 + 2*v**2, "(3.10) limiting Hessian at the origin")
    print("limiting density =", h)
    print("scaled quadratic part =", quadratic)
    print("limiting Hessian at the origin =", form)


def area(f):
    return integral(integral(f, x), y)


def boundary(f):
    return sum(integral(f.subs(x, i), y) + 2 * integral(f.subs(y, i), x) for i in (-1, 1))


def hinge(f):
    """Polynomial continuation in s of the interior integral in (3.6)."""
    return integral(integral((x - s*y) * f, x, s*y, 1), y)


def check_finite(n, signs):
    """Solve (3.7) over Q, then check the original profile from (3.2)."""
    factors = [1 - R(a**2, n**2) * square for a, square in zip(A, SQUARES)]
    p = sp.expand(prod(factors))
    others = [omit(factors, i) for i in range(4)]
    g = [sp.expand(square * other) for square, other in zip(SQUARES, others)]
    mass, edge = area(p), boundary(p)
    edge_hinge = integral((1 - s*y) * p.subs(x, 1), y) + 2 * sum(
        integral((x - s*i) * p.subs(y, i), x, s*i, 1) for i in (-1, 1)
    )
    p_hinge = hinge(p)
    divisor = s**2 - n*s + 1

    # A linear remainder vanishes at both conjugate roots iff both
    # coefficients vanish. Apply this to F and its derivative separately.
    def remainder(f):
        r = sp.rem(f, divisor, s)
        return sp.Matrix([r.coeff(s, 0), r.coeff(s, 1)])

    def column(f):
        return remainder(f).col_join(remainder(sp.diff(f, s)))

    constant = column(edge_hinge - edge / mass * p_hinge)
    system = sp.Matrix.hstack(*(column(area(term) / mass * p_hinge - hinge(term)) for term in g))
    weights = system.inv() * (-constant)
    check(system * weights + constant == sp.zeros(4, 1), f"N={n} linear system")
    check(all(w.is_Rational for w in weights), f"N={n} rationality")
    check(tuple(sp.sign(w) for w in weights) == signs, f"N={n} signs")

    # Reconstruct the density directly, independently of the cancellation in (3.4).
    twice_q = -sum(R(n**2, a**2) * w * other for a, w, other in zip(A, weights, others))
    mean = (edge + area(twice_q)) / mass
    density = sp.expand(mean * p - twice_q)
    coefficient = (edge - sum(area(term) * w for term, w in zip(g, weights))) / mass
    cancelled = coefficient * p + sum(w * term for w, term in zip(weights, g))
    check(sp.expand(density - cancelled) == 0, f"N={n} identity (3.4)")
    profile = edge_hinge - hinge(density)
    check(sp.rem(profile, divisor**2, s) == 0, f"N={n} double roots in (3.7)")

    decimals = ", ".join(f"{float(w):.9f}" for w in weights)
    print(f"N={n}  weights = ({decimals})  p coefficient = {float(coefficient):.9f}")


if __name__ == "__main__":
    check_limit()
    print("\nFinite systems (3.7), rounded for display")
    check_finite(10, (1, 1, 1, -1))
    check_finite(100, (1, 1, 1, 1))
    check_finite(1000, (1, 1, 1, 1))
    print("All exact checks passed.")
