"""Run from the package root with Python 3 and PARI/GP on PATH."""

import json
import os
import subprocess
from fractions import Fraction
from math import gcd


def request(*fields, fails=False):
    result = subprocess.run(
        ["gp", "-fq", "-s", "256M", "Eisenstein/scripts/cusp_basis/request.gp"],
        env={**os.environ, "CUSP_BASIS_REQUEST": ",".join(map(str, fields))},
        text=True, capture_output=True, check=False,
    )
    if fails:
        assert result.returncode != 0 and "error" in result.stdout, result
        return
    assert result.returncode == 0, result.stdout + result.stderr
    return json.loads(result.stdout)


def rational(scalar):
    assert len(scalar) <= 1
    return Fraction(int(scalar[0][0]), int(scalar[0][1])) if scalar else Fraction(0)


def convolution(left, right):
    return [sum(left[j] * right[n - j] for j in range(n + 1)) for n in range(len(left))]


def level_one_generators(count):
    # Delta = q * product (1-q^n)^24, E4 = 1+240*sum sigma_3(n) q^n.
    delta = [0, 1] + [0] * (count - 2)
    for n in range(1, count):
        for _ in range(24):
            for i in range(count - 1, n - 1, -1):
                delta[i] -= delta[i - n]
    e4 = [1] + [240 * sum(d**3 for d in range(1, n+1) if n % d == 0)
                for n in range(1, count)]
    delta2 = convolution(delta, delta)
    f = convolution(delta, convolution(e4, convolution(e4, e4)))
    return delta, [u - f[2]*v for u, v in zip(f, delta2)], delta2


def check_minor_and_scaling(cert):
    d = cert["dimension"]
    pivots = cert["pivot_rows"]
    assert len(pivots) == d and sorted(set(pivots)) == pivots
    table = [list(map(rational, col)) for col in cert["prefixes"]]
    minor = [list(map(rational, row)) for row in cert["pivot_coeffs"]]
    inverse = [list(map(rational, row)) for row in cert["pivot_inverse"]]
    for i in range(d):
        for j in range(d):
            assert minor[i][j] == table[j][pivots[i]]
            assert sum(inverse[i][k] * minor[k][j] for k in range(d)) == (i == j)
    if cert["upper_triangular"]:
        assert all(not any(table[j][:p]) and table[j][p] for j, p in enumerate(pivots))
    if cert["integral"]:
        assert all(c.denominator == 1 for col in table for c in col)
        for col, witnesses in zip(cert["coordinates"], cert["integral_multipliers"]):
            assert len(col) == len(witnesses)
            for (i, c), (j, b) in zip(col, witnesses):
                left, right = map(int, cert["factor_denominators"][i-1])
                assert i == j and rational(c) == int(b)*left*right
    return table


def main():
    count = 100
    delta, first, second = level_one_generators(count)
    assert check_minor_and_scaling(request(1, 12, 1, 0, 0, count)) == [delta]
    for integral in [0, 1]:
        cert = request(1, 24, 1, 1, integral, count)
        table = check_minor_and_scaling(cert)
        scales = list(map(int, cert["integral_scales"])) if integral else [1, 1]
        assert table == [[s*x for x in col] for s, col in zip(scales, [first, second])]
    cert = request(8, 3, 3, 1, 1, count)
    (col,) = check_minor_and_scaling(cert)
    assert col[:4] == [int(cert["integral_scales"][0])*i for i in [0, 1, -2, -2]]
    assert request(3, 3, 1, 1, 1, 0)["products"] == []
    assert request(1, 12, 1, 0, 0, 0)["prefixes"] == [[]]
    exotic = request(11, 2, 1, 1, 0, 4)
    assert exotic["field_order"] == 10
    assert list(map(rational, exotic["prefixes"][0])) == [0, 1, -2, -1]
    nonreal = request(17, 3, 3, 0, 0, count)
    assert nonreal["root_lower"] == [-1] + [0]*7
    assert nonreal["pivot_rows"] == [1, 2]
    assert len(nonreal["square_coordinates"]) == 2
    assert all(col and all(1 <= i <= len(nonreal["square_products"]) for i, _ in col)
               for col in nonreal["square_coordinates"])
    request(11, 2, 1, 1, 1, 4, fails=True)
    request(8, 3, 2, 0, 0, 100, fails=True)
    request("1+1", 3, 1, 0, 0, 10, fails=True)
    disjoint = request(8, 6, 5, 1, 0, 5)
    assert disjoint["dimension"] == 4
    check_minor_and_scaling(disjoint)
    assert all(f[0] >= 3 for _, left, right in disjoint["products"] for f in [left, right])
    # All three independent sums have nonzero summands at infinity. Check
    # cancellation for the actual coordinates at every denominator of level 16.
    principal = request(16, 4, 1, 1, 0, 5)
    assert principal["dimension"] == 3
    check_minor_and_scaling(principal)
    for d in [1, 2, 4, 8, 16]:
        constants = []
        for p, left, right in principal["products"]:
            assert p == 1
            product = Fraction(1)
            for w, alpha, beta, t in [left, right]:
                assert w == 2 and alpha == beta == [1, 1] and t > 1
                product *= (Fraction(gcd(d, t)**2, t) - 1) / 24
            constants.append(product)
        for col in principal["coordinates"]:
            assert sum(rational(c)*constants[i-1] for i, c in col) == 0
    # At level five the only conductor-one weight-four product is a
    # noncuspidal square. The full search recovers eta(z)^4 eta(5z)^4.
    fallback = request(5, 4, 1, 1, 0, 5)
    assert check_minor_and_scaling(fallback) == [[0, 1, -4, 2, 8]]
    print("GP requests, exact prefixes, pivots, cusp constants, integral witnesses and rejection cases passed.")


if __name__ == "__main__":
    main()
