# Cusp bases in Lean

`cusp_basis` constructs a complex basis indexed by `Fin d`. For every
positive level $N$ and weight $k\ge3$, the [Lean search](Search.lean)
produces a basis of $S_k(N,\chi)$ for every Dirichlet character $\chi$.
This includes dimension zero. The search can fail in weight two.

## A basis and its Fourier coefficients

```lean
import Eisenstein.CuspBasis

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
open scoped MatrixGroups
noncomputable section

@[cusp_basis_simps] def B : Module.Basis (Fin 3) ℂ (CuspForm 𝒮ℒ 40) := by
  cusp_basis

#print_cusp_basis B 4

example : (qExpansion 1 (B 2 : ℍ → ℂ)).coeff 3 = 1 := by
  eisenstein_coeff using B_2_first_coeffs

end
```

The three printed rows are `[0, 1, 0, 0]`, `[0, 0, 1, 0]` and `[0, 0, 0, 1]`.
The [attribute](Simps.lean) generates `B_i` and `B_i_first_coeffs` for each
index. For the ordinary selector, the first lemma gives the sparse product
expression. The second equates its first 100 coefficients with the corresponding
`Search.selectedPrefix` row. The proof can leave the search unevaluated.
Printing runs the executable. Proving a numeral requires a checked evaluation
or a theorem identifying that coefficient.

`#print_cusp_basis B n` takes a **count** starting at degree zero, up to 100.
The default count is the Sturm bound. In contrast, `basisWithExpansion` and
the [JSON script](../scripts/product_basis.lean) take an inclusive last degree.

Other supported spaces include `CuspForm (Gamma0 N) k` and
`cuspFormsWithCharacter k χ`. Use `1` for the principal character. The tactic
recognizes named Conrey characters. For another presentation, supply
`(conrey := a)` and identify the character when needed. The index size `d`
must equal the dimension. See the [principal](Tests.lean) and
[nonprincipal](NonprincipalTests.lean) examples.

## Reconstruction and optional properties

```lean
import Eisenstein.CuspBasis

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
noncomputable section

abbrev S := cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1)

@[cusp_basis_simps] def D : Module.Basis (Fin 1) ℂ S := by
  cusp_basis +upper_triangular

@[cusp_form_simps] def twiceDelta : S := by
  cusp_form_from_coeffs [0, 2] using D

example : first_coeffs 2 (twiceDelta.val : ℍ → ℂ) = [0, 2] :=
  twiceDelta_first_coeffs

end
```

[Reconstruction](Reconstruction.lean) solves for the basis coordinates
and checks the supplied list through the character Sturm bound
$\lfloor k[\mathrm{SL}_2(\mathbb Z):\Gamma_0(N)]/12\rfloor$, including
degree zero and the bound itself. Sturm's theorem gives uniqueness.

`+upper_triangular` requests a proof of increasing leading degrees.
`+integral` scales supported rational expressions to make all coefficients
integral, including those beyond the Sturm bound. The leading coefficients
may change. These options perform additional checks and need not succeed for
every basis. Use `cusp_basis_property D` to retrieve the corresponding
[properties](Properties.lean).

## Search and correctness

Open `WeightTwoCusps.Eisenstein.CuspBasis` to use the `Search` namespace.
`Search.basis N k a mode prefer` returns sparse expressions.
`Search.basisWithExpansion N k a last mode prefer` returns those expressions
and their Fourier rows in the same cyclotomic field. `none` uses the Sturm
bound and `some m` includes degree $m$. The executable defaults to
`allowTranslates := true` and `preferCertifiable := false`. Plain
`cusp_basis` uses the ordinary selector with flags `false true`.

For $N>0$, $k\ge3$, $1\le a\le N$ and $\gcd(a,N)=1$, the
[correctness theorems](Search/Complete.lean) apply for all four flag
combinations. Applying them requires no proof of a particular run.

| Theorem | Conclusion |
| --- | --- |
| `Search.basis_eq_ok` | The executable returns `Search.selectedData`. |
| `Search.basis_ok` | Those ordered expressions form a basis for `Search.targetCharacter N a`. |
| `Search.basisWithExpansion_eq_ok` | The expansion succeeds with the correct Fourier rows. |
| `Search.correctSelection` | `Search.IsConrey a χ` identifies the basis and its rows for $\chi$. |
| `Search.exists_correctSelection` | Each character has a label valid for all weights and modes above. |

[`Search.basisOfSelection`](Search/SpanningBasis.lean) packages the result as
a Mathlib basis, with `basisOfSelection_apply` and `basisOfSelection_prefix`
for its entries. For a successful weight-two computation,
[`basis_ok_of_run`](Search/Correctness.lean) and `basisWithExpansion_ok_of_run`
give the corresponding conditional results.

## Why the search succeeds

1. **Periods.** For a normalized newform $g$, the
   [sum of symmetrized Manin periods](Search/ToricHeckePeriod.lean) over
   reduced matrices of determinant $n>0$ equals $a_n(g)R(0,1)$, even when
   $n$ shares a prime factor with the level. The
   [period](Search/ToricPeriod.lean) is $i\Lambda(g,1)$.
2. **Nonvanishing.** The functional equation reduces the claim to the
   upper endpoint for the conjugate form. For $k\ge4$, a mean-square
   bound and [absolute Euler product convergence](Search/ToricLValue.lean)
   suffice. In [weight three](Search/ToricWeightThree.lean), odd parity
   makes $a_p/p$ purely imaginary at primes $p\equiv-1\pmod N$. This
   improves the Euler factor bound at those primes. A zero at $2$ would
   then bound every finite sum of their reciprocals by the same constant,
   contradicting the von Mangoldt residue estimate for the progression.
3. **Reindexing.** The [finite identity](Search/ToricReindex.lean) rewrites
   the period sum using convolutions of signed divisor sums indexed by
   $mx+\ell y=n$. Replacing $R(x,y)$ by $R(x,y)-R(x,0)+R(y,0)$ preserves
   the Manin relations and kills the derivative term. The
   [boundary correction](Search/ToricNormalization.lean) telescopes to
   one weighted divisor sum. [Weight extraction](Search/ToricGrading.lean)
   removes lower weights and the exceptional weight-two series. This proves
   [`Search.borisovGunnells_newform_toric`](Search/BorisovGunnells.lean),
   the newform case of Theorem 5.10 of Borisov and Gunnells,
   [*Toric modular forms of higher weight*](https://arxiv.org/abs/math/0203242).
4. **Ordinary products.** [Level raising](Search/ToricOldforms.lean) covers
   oldforms. Character orthogonality and
   [primitive dilations](Search/ToricPrimitive.lean) express the toric
   factors in the [normalization](../README.md) used by the catalogue.
   Projecting to $\chi$ retains singles of character $\chi$ and pairs
   whose characters multiply to $\chi$. The [Conrey enumeration](Search/CharacterCoverage.lean)
   covers all characters and the [field loop](Search/TiersComplete.lean)
   reaches the full character field if necessary.
5. **Fourier coordinates.** At the split prime $p\equiv1\pmod N$, the
   [Hecke difference](Search/SplitCusp.lean) $T_p-(1+p^{k-1})I$ maps
   modular forms onto the cusp space and restricts to an automorphism there.
   The search chooses independent targets from these differences and solves for
   their coordinates through the inclusive Sturm bound. The
   [exact solve](Search/ExhaustiveComplete.lean) succeeds once the
   ordinary columns span the cusp space, even with translates disabled.

## Checks

From the repository root, run the tests and the
[benchmark](../../benchmarks/cusp-basis/total-search.lean).

```sh
lake build Eisenstein.CuspBasis.Search.Tests
lake build Eisenstein.CuspBasis.Tests Eisenstein.CuspBasis.NonprincipalTests
lake env lean -j1 benchmarks/cusp-basis/total-search.lean
```

The tests check the spanning theorem, search results and generated examples
against Lean's standard axioms `propext`, `Classical.choice` and `Quot.sound`.
[Timings](BENCHMARKS.md) separate executable search, expansion, declarations
and literal coefficient proofs.
