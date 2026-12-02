"""Check the single-space catalogue export. Run at the repo root with GP on PATH."""

import argparse
import json
import os
import subprocess
from copy import deepcopy
from fractions import Fraction
from math import gcd
from pathlib import Path
from time import perf_counter

from import_matrix import lean_source


def export(level, weight, conrey):
    result = subprocess.run(
        ["gp", "-fq", "-s", "256M", "Eisenstein/scripts/export_product_bases.gp"],
        env={**os.environ, "EP_EXPORT_CASE": f"{level},{weight},{conrey}"},
        text=True, capture_output=True, check=True,
    )
    return json.loads(result.stdout)


def coefficients(scalar):
    return [Fraction(int(n), int(d)) for n, d in scalar]


def rat(scalar):
    values = coefficients(scalar)
    assert len(values) <= 1
    return values[0] if values else Fraction(0)


def check_catalogue(prefix):
    """Recreate all three exact matrix witnesses for every ordered GP record."""
    start = perf_counter()
    with Path(f"{prefix}-characters.jsonl").open(encoding="utf-8") as chars:
        labels = [(c["level"], c["conrey"]) for c in map(json.loads, chars)]
    assert labels == [(n, a) for n in range(1, 21) for a in range(1, n + 1) if gcd(a, n) == 1]
    count = 0
    with Path(f"{prefix}-bases.jsonl").open(encoding="utf-8") as bases:
        for weight in range(3, 13):
            for level, label in labels:
                record = json.loads(next(bases))
                assert (record["level"], record["weight"], record["conrey"]) == (level, weight, label)
                lean_source(record)
                count += 1
        assert next(bases, None) is None
    print(f"Checked the arithmetic witnesses for {count} catalogue spaces in {perf_counter()-start:.2f} s.")


def main(fixture, bundled_fixture=None):
    start = perf_counter()
    r = export(4, 7, 3)
    assert r["cusp_representatives"] == [[0, -1, 1, 0], [1, 0, 0, 1]]
    assert (r["field_order"], r["boundary_field_order"]) == (2, 4)
    at_zero, at_infinity = r["cusp_constants"]
    assert list(map(coefficients, at_zero)) == [
        [0, Fraction(5, 98304)], [], [0, Fraction(5, 65536)], [],
    ]
    # The first product is a counterexample to checking only infinity.
    assert not at_infinity[0] and at_zero[0]
    assert r["pivot_rows"] == [1, 2]
    for j, column in enumerate(r["coordinates"]):
        for constants in r["cusp_constants"]:
            for degree in range(2):
                assert sum(rat(c) * (coefficients(constants[i - 1]) + [0, 0])[degree]
                           for i, c in column) == 0
        for t, row in enumerate(r["product_coeffs"]):
            assert sum(rat(c) * rat(row[i - 1]) for i, c in column) == rat(r["pivot_coeffs"][t][j])
        for i, row in enumerate(r["pivot_inverse"]):
            assert sum(rat(c) * rat(r["pivot_coeffs"][t][j]) for t, c in enumerate(row)) == (i == j)
    # Some searches leave a gap in the one-based product identifiers. An
    # unused duplicate column must leave the ordered basis vectors unchanged.
    gap = deepcopy(r)
    gap["products"].insert(1, gap["products"][0])
    for row in gap["product_coeffs"] + gap["cusp_constants"]:
        row.insert(1, row[0])
    for column in gap["coordinates"]:
        for term in column:
            if term[0] > 1:
                term[0] += 1
    assert "productIds : Fin 4 → ℕ := ![1, 3, 4, 5]" in lean_source(gap)
    exotic = export(13, 5, 2)
    assert exotic["field_order"] == 12 and exotic["boundary_field_order"] == 156
    empty = export(3, 3, 1)
    assert empty["dimension"] == 0 and not empty["product_coeffs"]
    assert empty["cusp_representatives"] and empty["cusp_constants"] == [[]] * len(empty["cusp_representatives"])
    # Check the rational-polynomial witnesses, including the field extension
    # and the shape of matrices with zero columns.
    cases = [lean_source(record) for record in (r, exotic, empty)]
    if fixture:
        source, *more = cases
        # Share a single set of imports when measuring the three cases.
        imports = dict.fromkeys(line for case in cases for line in case.splitlines()
                                if line.startswith("public import "))
        imports["public import Eisenstein.CuspBasis.LevelFourEntries"] = None
        source = "module\n\n" + "\n".join(imports) + "\n\n" + source[source.index("/-!"):]
        for case in more:
            source += "\n" + case[case.index("namespace WeightTwoCusps."):]
        for name in ("root_eq", "boundary_check", "minor_check", "dual_check"):
            source = source.replace(f"\ntheorem {name} :", f"\n#time theorem {name} :")
        specialization = Path(__file__).parent / "cusp_basis" / "level_four_matrix_test.lean.in"
        source += "\n" + specialization.read_text(encoding="utf-8")
        fixture.write_bytes(source.encode("utf-8"))
    if bundled_fixture:
        eight = export(8, 3, 3)
        sources = [lean_source(record, bundled=True) for record in (r, eight, exotic, empty)]
        imports = dict.fromkeys(line for src in sources for line in src.splitlines()
                                if line.startswith("public import "))
        imports["public import Eisenstein.CuspBasis.LevelFourEntries"] = None
        parts = ["module\n\n" + "\n".join(imports), sources[0][sources[0].index("/-!"):]]
        parts += [src[src.index("namespace WeightTwoCusps."):] for src in sources[1:]]
        fixture_dir = Path(__file__).parent / "cusp_basis"
        parts += [(fixture_dir / filename).read_text(encoding="utf-8") for filename in
                  ("level_four_matrix_test.lean.in", "level_four_bundled_test.lean.in")]
        bundled_fixture.write_bytes("\n\n".join(parts).encode("utf-8"))
    r["pivot_inverse"][0][0] = []
    try:
        lean_source(r)
    except ValueError as err:
        assert "matrix identity fails" in str(err)
    else:
        raise AssertionError("accepted a corrupted Fourier dual")
    print(f"GP export and matrix-witness regressions passed in {perf_counter()-start:.2f} s.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-fixture", type=Path, help="write all three Lean checks into one module")
    parser.add_argument("--bundled-fixture", type=Path,
                        help="write bundled level 4, 8, 13 and empty-space acceptance checks")
    parser.add_argument("--check-catalogue", type=Path, metavar="PREFIX",
                        help="also check every record from a full GP export at PREFIX-{characters,bases}.jsonl")
    args = parser.parse_args()
    main(args.lean_fixture, args.bundled_fixture)
    if args.check_catalogue:
        check_catalogue(args.check_catalogue)
