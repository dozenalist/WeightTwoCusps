# Eisenstein series with character

Import `Eisenstein` and open `WeightTwoCusps.Eisenstein` and `UpperHalfPlane`.
`eisensteinSeries k χ` takes an integer weight and a complex Dirichlet character
modulo any positive level. `ofCharacter k χ hχ` is its positive-weight,
parity-compatible specialization. The two-character constructor
`series k ψ φ t hpar` also takes a positive dilation `t`. If the moduli of
`ψ` and `φ` are `u` and `v`, its natural level is `tuv`. The nebentypus
at a multiple `N` of that level is the product of the characters induced to `N`.
Different character pairs and dilations can have the same nebentypus.

For a bundled form with a prescribed, possibly imprimitive nebentypus in weight
at least three, use `complementaryCharacterForm χ hk`. This places `χ` on the
complementary divisor. For example, for the principal character modulo four in
weight four its coefficient at degree four is `64`. Putting the same character
on the weighted divisor with `ofCharacter` gives `1`.

## Normalization

Write `q = exp(2πiz)`. For the undilated series the first positive coefficient
is one. For a positive index `n = tm` the coefficient of the raised series is

$$
  a_n = \sum_{d\mid m}\psi(m/d)\,\phi(d)\,d^{k-1}.
$$

The other positive coefficients vanish. Dilation preserves the constant

$$
  a_0 = -\mathbf{1}_{u=1}\frac{B_{k,\phi}}{2k}
        -\mathbf{1}_{k=1,\ v=1}\frac{B_{1,\psi}}{2}.
$$

The Bernoulli sum uses representatives `1,…,v`, with the zero class evaluated
at the endpoint 1. Swapping the characters in weight one preserves both the
divisor sum and the constant. In the existing PARI script `ep_base_coeffs`,
`alpha` is Lean’s `φ` and `beta` is Lean’s `ψ`.

At level one Mathlib normalizes its even-weight `ModularForm.E` to have constant
one. For example, its weight-four coefficient at degree six is `60480`, while
the first-coefficient-normalized series has `252`. In weight two the trivial
pair gives `-E₂/24`. The modular correction at level `t` is TauCeti’s
`correctedE2 t = E₂(z) − t E₂(tz)`, in Mathlib’s normalization. The PARI
script scales this correction by `-1/24`. At weight zero the single-character
constructor returns one for the trivial character. It returns zero for the
other characters at weight zero, for negative weights, and for incompatible parity.

## Proof

1. **Convergence and coefficient extraction.** Bound the absolute twisted
   divisor sum by the ordinary divisor sum, then by `n^k`. On every smaller
   disc the resulting polynomial times a geometric progression is summable.
   The scalar power series therefore has radius at least one. Composing its sum
   with the q-parameter gives a holomorphic function on the upper half-plane.
   On the punctured q-disc its sum equals Mathlib’s cusp function by inversion
   of the q-parameter. Continuity gives the same value at zero. Uniqueness of
   the analytic expansion gives `qExpansion_series_coeff` and the whole-power-series
   identity `qExpansion_series`. Periodicity identifies the constant with
   Mathlib's `valueAtInfty`. Exchanging complementary divisors proves the
   weight-one symmetry `fourierCoeff_one_swap`. The support rule gives the substitution
   `q ↦ q^t`. [Fourier.lean](Fourier.lean)
2. **Modularity and positive coefficients.** In weight at least three TauCeti
   constructs a modular form by summing a character weight over lattice rows.
   Right multiplication by a matrix permutes the rows and gives the product
   character on its lower-right entry. Absolute convergence permits grouping by
   residue class. The Lipschitz formula expands each row, parity pairs opposite
   rows, and collecting products of positive indices gives a divisor sum. For
   primitive `φ` its finite Fourier transform contributes a Gauss sum. Dividing
   by the first coefficient cancels that factor. [TauCeti’s Fourier proof](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean)
3. **The constant row.** Apply the Fourier series of the Bernoulli polynomial
   at each residue fraction. Multiply by the character value, sum over the
   finite residue group, and use discrete Fourier inversion for the primitive
   character. Changing the integer summation index from `d` to `−d` gives the
   sign in `(−2πi)^k`. The remaining finite sum is the generalized Bernoulli
   number. The factor `ψ(0)` kills this row when `u > 1`. [Bernoulli.lean](Bernoulli.lean)
4. **Comparison with the bundled form.** Apply the constant-row identity to the
   normalized lattice series. Combine it with the positive coefficient formula
   and TauCeti’s level-raising theorem. Uniqueness of the sum at each point gives
   `series_eq_raised`. The theorem covers `k ≥ 3`, arbitrary `ψ`, primitive
   `φ`, and `tuv ∣ N`. For two primitive characters, `modularForm a hk` uses
   TauCeti’s `CharIndex N k`. The formula for TauCeti’s undilated form at any
   admissible level follows because its positive coefficients determine the
   modular form in nonzero weight. The all-weight Fourier theorems also apply to
   imprimitive characters. In weights one and two they establish holomorphy
   and coefficients at infinity. The separate `correctedE2` construction
   supplies the weight-two modular form for the trivial pair. The identity
   `series_two_sub_dilate` identifies it with the difference of the corresponding
   Fourier series, including the factor of `−1/24`. [ModularForm.lean](ModularForm.lean) · [WeightTwo.lean](WeightTwo.lean)

## On-demand cusp bases

Use `cusp_basis` for a PARI-generated, Lean-certified product basis and
`cusp_form_from_coeffs` for reconstruction through the character Sturm bound.
See the examples, supported analytic cases and step-by-step proof roadmap in
[On-demand cusp bases](CuspBasis/README.md).

## Coefficient tactic

```lean
import Eisenstein
open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane

example : (qExpansion 1 ModularForm.E₄).coeff 6 = 60480 := by
  eisenstein_coeff

example : (qExpansion 1 (TauCeti.EisensteinSeries.correctedE2 54)).coeff 54 = -1584 := by
  eisenstein_coeff
```

`eisenstein_coeff` factors the requested index. For each prime power it uses the
finite Euler factor, then proves the factors multiply back to the requested index.
Primality, coprimality, the Bernoulli recurrence, and arithmetic equalities are
checked by the Lean kernel. At a prime only the two character values at that
prime are needed. A `CharacterTable χ` can supply these values for any index
via reduction modulo its level. Pass its lookup lemma and its definition as in
`eisenstein_coeff [tab.apply_nat, tab]`. Character-value hypotheses also work.

Use `eisenstein_coeff` on `first_coeffs m f` to prove a prefix for degrees
`0,…,m−1`. Given that theorem as `prefix`, `eisenstein_coeff using prefix`
reads an entry and checks its bound without recomputing the coefficient. Use the
same syntax on a `first_coeffs n f` goal to reuse the first `n` entries of a
certified longer list. To increase precision, use `eisenstein_coeff extending prefix`
or `eisenstein_coeff extending prefix [tab.apply_nat, tab]`. Lean checks that the old
entries agree and evaluates only the additional degrees. When several proofs use
the same long list, giving the list a name also avoids elaborating its complex
numerals at every use. See the
quadratic-character example, the two weight-one constants, and the large-prime
case in the [regression tests](Tactic/Tests.lean).

Run `lake build Eisenstein Eisenstein.Tactic.Tests` to check the library and examples.

## Product bases by weight, level and character

The generated catalogue contains the exact PARI product expressions for all 1,280
character spaces of weights 3–12 and levels 1–20. Its basis modules give the available
analytic proofs and state any remaining hypotheses for each space. [Catalogue and build instructions](Weights/README.md)

`productFactorRealization` constructs the GP factor from a primitive character
pair in every positive weight, including weight one and the corrected weight-two
pair. `constantTermAt_productFactorRealization` gives its value at each cusp
as a finite expression. For a linear combination of products, the matrix
certificate checks that the constants cancel at all singular cusps. A left
inverse for a Fourier minor and a dimension bound then certify a basis.
[Constructors, examples and certification commands](CuspBasis/GP_CERTIFICATION_ROADMAP.md)

### Products

To construct a product in the cusp space with its weight, level and character,
see [Cuspidal products](CuspProduct/README.md).

```lean
example : first_coeffs 4 (ModularForm.E₄.mul ModularForm.E₆) =
    [1, -264, -135432, -5196576] := by eisenstein_coeff

example : (qExpansion 1 (fun z ↦ ModularForm.E₄ z * ModularForm.E₆ z)).coeff 2 =
    -135432 := by eisenstein_coeff
```

The same tactic accepts pointwise products of character series, squares and nested
products. Pass character-value lemmas in the usual brackets. To reuse two existing
factor tables, write `eisenstein_coeff using leftPrefix, rightPrefix`. A hypothesis
of the form `first_coeffs m f = xs` is also available automatically. Use
`attribute [local eisenstein_cache] leftPrefix rightPrefix` to reuse named
tables throughout a section. A longer certificate supplies its first requested
entries. A shorter certificate supplies its known entries and the tactic computes
the missing tail. A certificate for a whole product also supports `using` and
`extending`. Registering the product table lets subsequent individual-degree
goals read it directly.

1. Analyticity of each factor at the cusp gives Mathlib's `qExpansion_mul`.
   The power-series multiplication theorem expresses degree $n$ as the sum
   of $a_i b_{n-i}$ for $0 \le i \le n$. A request through degree $n$ therefore
   needs only the first $n+1$ entries of each factor. Nested products apply the
   same theorem recursively. [Product.lean](Tactic/Product.lean)
2. For rational factor tables, clear one common denominator per factor. To
   certify a whole prefix, evaluate each resulting integer polynomial at a base
   larger than the sum-of-absolute-values bound for the convolution error.
   Divisibility of the evaluation error by the requested power of that base
   proves equality of every requested coefficient, including signed entries.
   A single degree or an extension uses the requested Cauchy diagonals.
   Each arithmetic certificate is checked by Lean's kernel.
   [ProductEvaluation.lean](Tactic/ProductEvaluation.lean)
3. With nonreal or symbolic coefficients the same Cauchy identity works over
   `ℂ`. The tactic evaluates the finite sums with the supplied character
   identities. [Product tests](Tactic/Tests.lean)

Run `lake env lean Eisenstein/scripts/BenchmarkProducts.lean` to time 100
coefficients with fresh and certified factor tables, squares, and individual
degrees. The benchmark uses the level-one divisor sums for $E_8$ and $E_{10}$
as independent expected values. It also checks the square of the weight-three
series with character $\chi_4$ against a direct convolution, including its
constant $1/16$. Each reported time covers elaboration and kernel checking of
one theorem after imports.

One local run with Lean 4.35.0 gave the following times.

| Goal | Certified tables available | Time |
| --- | --- | ---: |
| First 100 coefficients of $E_4 E_6$ | None | 8.52 s |
| First 100 coefficients of $E_4 E_6$ | Both factors | 0.75 s |
| First 100 coefficients of $E_4^2$ | $E_4$ | 0.47 s |
| First 100 coefficients of the weight-three $\chi_4$ square | One factor | 0.39 s |
| Degree 99 of $E_4 E_6$ | Product through degree 99 | 0.094 s |
