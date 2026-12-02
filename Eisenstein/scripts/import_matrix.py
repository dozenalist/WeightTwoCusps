"""Read a GP basis record and emit a checked Lean matrix module.

With --bundled the module constructs the columns in the catalogue character
space and checks the dimension. Its basisOfBundledEntries constructor takes
proofs that the cusp constants at the exported representatives equal B and
the Fourier coefficients at the exported degrees equal A.
"""

import argparse
import json
import os
import subprocess
import sys
from fractions import Fraction
from math import gcd, lcm
from pathlib import Path

from generate_weights import char_ns, vector


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def add(p, q, sign=1):
    result = p + [0] * max(0, len(q) - len(p))
    for i, b in enumerate(q):
        result[i] += sign * b
    return trim(result)


def multiply(p, q):
    if not p or not q:
        return []
    result = [0] * (len(p) + len(q) - 1)
    # Embedding a smaller cyclotomic field leaves gaps between its exponents.
    terms = [(j, b) for j, b in enumerate(q) if b]
    for i, a in enumerate(p):
        if a:
            for j, b in terms:
                result[i+j] += a*b
    return trim(result)


def quotient(p, monic):
    """Supply a witness only when the rational-polynomial division is exact."""
    remainder = p[:]
    result = [0] * max(0, 1 + len(p) - len(monic))
    while len(remainder) >= len(monic):
        shift = len(remainder) - len(monic)
        a = result[shift] = remainder[-1]
        for i, b in enumerate(monic):
            remainder[shift+i] -= a*b
        trim(remainder)
    if remainder:
        raise ValueError("matrix identity fails in the specified cyclotomic embedding")
    return result


def cyclotomic_witness(m):
    # In the Möbius product for Φ_m, the positive factors include X^m - 1.
    factors = [(m, 1)]
    remaining, prime = m, 2
    while prime <= remaining:
        if prime * prime > remaining:
            prime = remaining
        if remaining % prime == 0:
            factors += [(d // prime, -sign) for d, sign in factors]
            while remaining % prime == 0:
                remaining //= prime
        prime += 1
    num = [d for d, sign in factors if sign > 0]
    den = [d for d, sign in factors if sign < 0]

    def product(ds):
        p = [1]
        for d in ds:
            p = add([0] * d + p, p, sign=-1)
        return p

    return quotient(product(num), product(den)), num[1:], den


def embedded(order, common, coeffs):
    if not coeffs:
        return []
    stride = common // order
    p = [0] * (1 + stride * (len(coeffs) - 1))
    for i, (numerator, denominator) in enumerate(coeffs):
        # The JSON format uses *decimal strings*, including for large integers.
        p[i * stride] = Fraction(int(numerator), int(denominator))
    return trim(p)


def table(entries, height, width, order, common):
    if len(entries) != height or any(len(row) != width for row in entries):
        raise ValueError(f"expected a {height} by {width} matrix")
    return [[embedded(order, common, s) for s in row] for row in entries]


def scale(p, n):
    return [n * a for a in p]


def integer_table(rows):
    den = lcm(*(c.denominator for row in rows for p in row for c in p))
    return [[[(c * den).numerator for c in p] for p in row] for row in rows], den


def witnesses(left, right, target, phi):
    left, da = left
    right, db = right
    target, dc = target
    result = []
    for row, targets in zip(left, target, strict=True):
        witnesses_row = []
        for j, expected in enumerate(targets):
            value = []
            for a, b in zip(row, right, strict=True):
                value = add(value, multiply(a, b[j]))
            diff = add(scale(value, dc), scale(expected, da*db), sign=-1)
            witnesses_row.append(quotient(diff, phi))
        result.append(witnesses_row)
    return result


def polynomial(p):
    entries = list(map(str, p))
    if len(entries) > 8:
        return 'gpPoly% "' + " ".join(entries) + '"'
    return "[" + ", ".join(entries) + "]"


def matrix_literal(rows, stride=1):
    def entry(p):
        if stride == 1 or len(p) <= 1:
            return polynomial(p)
        return f"Coeffs.expand {stride} {polynomial(p[::stride])}"
    return vector(vector(entry(p) for p in row) for row in rows)


def factor(f):
    k, (v, a), (u, b), t = f
    if any(type(i) is not int or i < 1 for i in (k, v, a, u, b, t)):
        raise ValueError("expected positive integral factor parameters")
    return f"(productFactor {k} (characters {v} {a}) (characters {u} {b}) {t})"


def bundled_columns(r, used, labels):
    """Construct and identify each distinct factor, character product, and column once."""
    n, k, a, d = (r[key] for key in ("level", "weight", "conrey", "dimension"))
    char = char_ns(n, a)
    order = sum(gcd(i, n) == 1 for i in range(n))
    out = []
    factors = {}
    character_products = {}
    columns = []

    def exps(c):
        return f"exponents_{c[0]}_{c[1]}"

    def factor_data(desc):
        w, weighted, complementary, t = desc
        pair = (tuple(complementary), tuple(weighted))
        key = (w, pair, t)
        if key not in factors:
            name = f"factor{len(factors)+1}"
            psi, phi = [char_ns(*c) for c in pair]
            signs = ", ".join(dict.fromkeys(f"{c}.at_neg_one" for c in (psi, phi)))
            constructor = "productFactorRealization" if w == 1 else "productFactorRealizationOfTwoLe"
            weight_proof = "" if w == 1 else " (by decide)"
            out.append(f"""
def {name} := {constructor} (N := {n})
  {psi}.character {phi}.character {w} {t}{weight_proof} (by decide)
  (by norm_num [{signs}]) {psi}.primitive {phi}.primitive
""")
            factors[key] = name
        return factors[key], pair

    for c in sorted(labels):
        ns = char_ns(*c)
        proof = ("CharacterExponents.principal" if c[1] == 1 else
                 f"CharacterExponents.catalogue {ns}.exponents (by decide)")
        out.append(f"\ndef {exps(c)} : CharacterExponents {order} {ns}.character :=\n  {proof}\n")

    for j, i in enumerate(used):
        prime, left, right = r["products"][i]
        left_name, lpair = factor_data(left)
        right_name, rpair = factor_data(right)
        pairs = (lpair, rpair)
        if pairs not in character_products:
            name = f"columnCharacter{len(character_products)+1}"
            chars, tables = [], []
            for psi, phi in pairs:
                chars.append(f"raisedFactorCharacter (N := {n}) {char_ns(*psi)}.character "
                             f"{char_ns(*phi)}.character (by decide)")
                tables.append(f"(({exps(psi)}.changeLevel (M := {n}) (by decide)).mul "
                              f"({exps(phi)}.changeLevel (M := {n}) (by decide)))")
            out.append(f"""
theorem {name} : {chars[0]} *
    {chars[1]} = {char}.character :=
  CharacterExponents.eq_of_values ({tables[0]}.mul {tables[1]})
    {exps((n, a))} (by decide +kernel)
""")
            character_products[pairs] = name
        name = f"column{i+1}"
        hecke = "Or.inl rfl" if prime == 1 else "Or.inr ⟨by decide, by decide⟩"
        out.append(f"""
def {name} : CharacterRealization {k} {char}.character (products usedCharacter {j}) := by
  rw [← {character_products[pairs]}]
  exact realizedProductColumn (w := {k}) (by decide) (by decide)
    {left_name} {right_name} {prime} ({hecke})
""")
        columns.append(name)

    coe = ("  fin_cases i\n" + "\n".join(f"  · exact {col}.property" for col in columns)
           if columns else "  exact Fin.elim0 i")
    out.append(f"""
def bundledProducts : Fin {len(columns)} → modFormCharSpace {k} {char}.character.toUnitHom :=
  {vector(f'{col}.val' for col in columns)}

theorem bundledProducts_coe (i : Fin {len(columns)}) :
    ((bundledProducts i).val : ℍ → ℂ) = products usedCharacter i := by
{coe}

theorem dimensionUpper : Module.finrank ℂ (cuspFormsWithCharacter {k} {char}.character) ≤ {d} :=
  (CharacterDimension.finrank_eq_cuspDim {char}.kernel {k} (by decide)).le.trans (by decide +kernel)

/-- Supply the Fourier and cusp entries of the bundled columns to recover the exported basis. -/
def basisOfBundledEntries
    (hB : productBoundaryMatrix representatives bundledProducts = B)
    (hA : productFourierMatrix degrees bundledProducts = A) :
    Module.Basis (Fin {d}) ℂ (cuspFormsWithCharacter {k} {char}.character) :=
  basis bundledProducts hB hA dimensionUpper

@[simp] theorem basisOfBundledEntries_apply (hB hA) (j : Fin {d}) :
    ((basisOfBundledEntries hB hA j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, products usedCharacter i)) :=
  basis_apply bundledProducts hB hA dimensionUpper bundledProducts_coe j
""")
    return "".join(out)


def lean_source(r, *, bundled=False):
    n, k, a, d, m, common = (r[key] for key in
                              ("level", "weight", "conrey", "dimension", "field_order", "boundary_field_order"))
    if any(type(x) is not int or x < 1 for x in (n, k, a, m, common)) or common % m:
        raise ValueError("invalid level, weight, label or cyclotomic field orders")
    if type(d) is not int or d < 0:
        raise ValueError("invalid dimension")
    size = len(r["products"])
    coords = [[[] for _ in range(d)] for _ in range(size)]
    if len(r["coordinates"]) != d:
        raise ValueError("coordinate vector count differs from dimension")
    for j, col in enumerate(r["coordinates"]):
        last = 0
        for i, value in col:
            if type(i) is not int or not last < i <= size:
                raise ValueError(f"invalid one-based product index in vector {j+1}")
            coords[i-1][j] = embedded(m, common, value)
            last = i
    # As in the catalogue generator, omit unused products but retain their GP labels.
    used = [i for i, row in enumerate(coords) if any(row)]
    p = len(used)
    C = [coords[i] for i in used]
    products = []
    labels = {(n, a)}
    for i in used:
        hecke, left, right = r["products"][i]
        if type(hecke) is not int or hecke < 1 or left[0] + right[0] != k:
            raise ValueError(f"invalid product descriptor for GP column {i+1}")
        products.append(f"productColumn {k} {hecke} {factor(left)} {factor(right)}")
        labels.update(tuple(label) for f in (left, right) for label in f[1:3])
    reps = []
    for x, y, z, t in r["cusp_representatives"]:
        if any(type(v) is not int for v in (x, y, z, t)) or x*t-y*z != 1:
            raise ValueError("invalid cusp matrix")
        reps.append(f"⟨!![{x}, {y}; {z}, {t}], by decide⟩")
    h = len(reps)
    degrees = r["pivot_rows"]
    if (len(degrees) != d or sorted(set(degrees)) != degrees or
            any(type(i) is not int or not 0 < i <= r["sturm_bound"] for i in degrees)):
        raise ValueError("invalid Fourier degrees")
    A = [[row[i] for i in used] for row in table(r["product_coeffs"], d, size, m, common)]
    B = [[row[i] for i in used] for row in table(r["cusp_constants"], h, size, common, common)]
    minor = table(r["pivot_coeffs"], d, d, m, common)
    D = table(r["pivot_inverse"], d, d, m, common)
    B, A, C, D, minor = map(integer_table, (B, A, C, D, minor))
    phi, num, den = cyclotomic_witness(common)
    ns = f"WeightTwoCusps.Eisenstein.GP.Level{n}.Weight{k}.Char{a}"
    levels = sorted({level for level, _ in labels})
    catalogue = all((Path("Eisenstein/Characters") / f"{level}.lean").is_file() for level in levels)
    imports = "".join(f"public import Eisenstein.Characters.«{level}»\n" for level in levels) if catalogue else ""
    if bundled:
        if not catalogue or k < 2:
            raise ValueError("bundled columns require catalogue character levels and weight at least two")
        uses_weight_one = any(f[0] == 1 for i in used for f in r["products"][i][1:])
        module = "TorsionWeightOneRealization" if uses_weight_one else "FactorRealization"
        imports += (f"public import Eisenstein.{module}\n"
                    "public import Eisenstein.CuspBasis.CharacterExponents\n"
                    "public import Dimension.Character.General\n")
    source = f"""module

public import Eisenstein.CuspBasis.CyclotomicMatrix
public import Eisenstein.CuspBasis.Matrix
{imports}
/-! Matrix certificate for level {n}, weight {k}, Conrey {a}.
Generated by `Eisenstein/scripts/import_matrix.py`. -/

@[expose] public noncomputable section

open scoped MatrixGroups
open UpperHalfPlane

namespace {ns}

def productIds : Fin {p} → ℕ := {vector(i+1 for i in used)}
def products ({"characters" if p else "_characters"} : (n : ℕ) → ℕ → DirichletCharacter ℂ n) : Fin {p} → ℍ → ℂ :=
  {vector(products)}
def representatives : Fin {h} → SL(2, ℤ) := {vector(reps)}
def degrees : Fin {d} → ℕ := {vector(degrees)}

def root := ZMod.stdAddChar (1 : ZMod {common})
def relation : Coeffs := {polynomial(phi)}
theorem root_eq : Coeffs.eval root relation = 0 :=
  Coeffs.root_relation {common} relation {num} {den} (by decide +kernel) (by decide +kernel)
"""
    for name, height, width, (rows, denom) in [("B", h, p, B), ("A", d, p, A), ("C", p, d, C),
                                      ("D", d, d, D), ("minor", d, d, minor)]:
        stride = 1 if name == "B" else common // m
        source += f"""
def {name}Entries : Matrix (Fin {height}) (Fin {width}) Coeffs := {matrix_literal(rows, stride)}
def {name} := Coeffs.values root {denom} {name}Entries
"""
    for name, l, b, target, expected, left, right, output, height, width in [
            ("boundary_check", "B", "C", f"(Coeffs.zeros {h} {d})", "0", B, C,
             ([[[] for _ in range(d)] for _ in range(h)], 1), h, d),
            ("minor_check", "A", "C", "minorEntries", "minor", A, C, minor, d, d),
            ("dual_check", "D", "minor", f"(Coeffs.identity {d})", "1", D, minor,
             ([[[1] if i == j else [] for j in range(d)] for i in range(d)], 1), d, d)]:
        qs = witnesses(left, right, output, phi)
        source += f"""
def {name}Quotient : Matrix (Fin {height}) (Fin {width}) Coeffs := {matrix_literal(qs)}
theorem {name} : {l} * {b} = {expected} := by
  simpa only [{l}, {b}, {expected + ", " if expected == "minor" else ""}Coeffs.values_zeros, Coeffs.values_identity] using
    Coeffs.checkedMul root relation root_eq {left[1]} {right[1]} {output[1]}
      {l}Entries {b}Entries {target} {name}Quotient
      (by decide +kernel)
"""
    source += f"""
/-- Use the checked scalar matrices after identifying the Fourier and boundary rows. -/
def basisOfEntries {{χ : DirichletCharacter ℂ {n}}}
    (P : Fin {p} → modFormCharSpace {k} χ.toUnitHom) (K : CharacterKernel χ)
    (hR : CoversSingularCusps K representatives)
    (hB : productBoundaryMatrix representatives P = B) (hA : productFourierMatrix degrees P = A)
    (hdim : Module.finrank ℂ (cuspFormsWithCharacter {k} χ) ≤ {d}) :
    Module.Basis (Fin {d}) ℂ (cuspFormsWithCharacter {k} χ) :=
  productMatrixBasis P C K representatives hR degrees D
    (by rw [hB, boundary_check]) (by rw [hA, minor_check, dual_check]) hdim

theorem basisOfEntries_apply {{χ : DirichletCharacter ℂ {n}}}
    (P : Fin {p} → modFormCharSpace {k} χ.toUnitHom) (K : CharacterKernel χ)
    (hR hB hA hdim) (characters : (n : ℕ) → ℕ → DirichletCharacter ℂ n)
    (hP : ∀ i, ((P i).val : ℍ → ℂ) = products characters i) (j : Fin {d}) :
    ((basisOfEntries P K hR hB hA hdim j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, products characters i)) := by
  rw [basisOfEntries, productMatrixBasis_apply]
  simp_rw [hP]
"""
    if catalogue:
        char = f"Conrey.Level{n}.Char{a}"
        branches = "".join(f"  | {level}, {label} => Conrey.Level{level}.Char{label}.character\n"
                           for level, label in sorted(labels))
        source += f"""
/-- Character lookup for the labels occurring in this certificate. -/
def usedCharacter : (n : ℕ) → ℕ → DirichletCharacter ℂ n
{branches}  | _, _ => 1

theorem coverage : CoversSingularCusps {char}.kernel representatives := by
  unfold CoversSingularCusps
  decide +kernel

def basis (P : Fin {p} → modFormCharSpace {k} {char}.character.toUnitHom)
    (hB : productBoundaryMatrix representatives P = B) (hA : productFourierMatrix degrees P = A)
    (hdim : Module.finrank ℂ (cuspFormsWithCharacter {k} {char}.character) ≤ {d}) :
    Module.Basis (Fin {d}) ℂ (cuspFormsWithCharacter {k} {char}.character) :=
  basisOfEntries P {char}.kernel coverage hB hA hdim

@[simp] theorem basis_apply (P : Fin {p} → modFormCharSpace {k} {char}.character.toUnitHom)
    (hB hA hdim) (hP : ∀ i, ((P i).val : ℍ → ℂ) = products usedCharacter i) (j : Fin {d}) :
    ((basis P hB hA hdim j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, products usedCharacter i)) :=
  basisOfEntries_apply P {char}.kernel coverage hB hA hdim usedCharacter hP j
"""
    if bundled:
        source += bundled_columns(r, used, labels)
    return source + f"\nend {ns}\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", type=int, nargs=3, metavar=("LEVEL", "WEIGHT", "CONREY"),
                        help="run the GP exporter for one space instead of reading JSON on stdin")
    parser.add_argument("-o", "--output", type=Path, help="write the UTF-8 Lean module here")
    parser.add_argument("--bundled", action="store_true",
                        help="also realize the GP columns in the target catalogue character space")
    args = parser.parse_args()
    if args.case:
        request = ",".join(map(str, args.case))
        gp = subprocess.run(["gp", "-fq", "-s", "256M", "Eisenstein/scripts/export_product_bases.gp"],
                            env={**os.environ, "EP_EXPORT_CASE": request}, capture_output=True)
        if gp.returncode:
            sys.stderr.buffer.write(gp.stderr + gp.stdout)
            sys.exit(gp.returncode)
        record = json.loads(gp.stdout)
    else:
        record = json.load(sys.stdin)
    output = lean_source(record, bundled=args.bundled).encode("utf-8")
    if args.output:
        args.output.write_bytes(output)
    else:
        sys.stdout.buffer.write(output)
