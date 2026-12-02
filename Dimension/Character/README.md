# Cusp forms with Dirichlet character

The Cohen–Oesterlé formula gives the complex dimension of `S_k(Γ₀(N), χ)` for
every positive level `N`, every Dirichlet character `χ` modulo `N`, and every
integer weight `k ≥ 2`. It includes imprimitive characters at their given level.
Use `import Dimension.Character` and open `WeightTwoCusps.CharacterDimension`.
The public theorems take a natural-number weight and a proof of `2 ≤ k`.
For the rational and executable versions, `K : CharacterKernel χ` records
which units the character sends to one.
[General.lean](General.lean)

| Theorem | Conclusion |
| --- | --- |
| `finrank_eq_formula K k hk` | The dimension, cast to `ℚ`, equals the exact arithmetic expression `formula k K.contains`. |
| `finrank_eq_cuspDim K k hk` | The natural-number dimension equals `cuspDim k hk K`, executable when the kernel test `K.contains` is executable. |
| `finrank_eq_cohenOesterle χ k hk hp` | For `hp : χ (-1) = (-1 : ℂ)^k`, the dimension, cast to `ℂ`, equals the classical character sums and conductor expression `cohenOesterle k χ`. |

For compatible parity the formula is

$$
\dim_{\mathbb C} S_k(\Gamma_0(N),\chi) =
\mathbf 1_{k=2,\,\chi=1} + \frac{k-1}{12}\psi(N)
+ \gamma_4(k)\nu_2(\chi) + \gamma_3(k)\nu_3(\chi)
- \frac{\nu_\infty(\chi)}{2}.
$$

Here `ψ(N)` is the index of Γ₀(N), the elliptic sums run over the roots of
`x²+1` and `x²+x+1` modulo `N`, and `ν∞(χ)` counts cusps where the character
is trivial on the primitive translation. At incompatible parity the dimension
and the executable formula are both zero. The notation follows Quer's
Theorem 2.3, which states Cohen and Oesterlé's Théorème 1. The coefficients
`γ₄(k)` are 1/4, 0, −1/4, 0 in residue classes 0 through 3 modulo 4.
The coefficients `γ₃(k)` are 1/3, 0, −1/3 in residue classes 0 through 2 modulo 3.
[Arithmetic terms](Arithmetic.md) · [Quer, *Dimensions of spaces of modular forms for ΓH(N)*](https://www.impan.pl/shop/publication/transaction/download/product/82407)

## Proof and supporting results

| Section | Lean file | Purpose |
| --- | --- | --- |
| Analytic space | [Space.lean](Space.lean) | Diamond eigenspace, slash law, parity and the principal character |
| Finite arithmetic | [Arithmetic.lean](Arithmetic.lean) | Evaluate the formula from a decidable character kernel |
| Character input | [Input.lean](Input.lean) | Encode every character by finite exponents and induce to a multiple of the level |
| Character sums | [Formula.lean](Formula.lean) | Prove the rational expression equals the classical complex expression |
| General dimension theorem | [General.lean](General.lean) | Prove the three public dimension formulas from the character divisor, weight two and the level-one theorem |
| Intermediate levels | [Intermediate.lean](Intermediate.lean) | Decompose dimensions under restriction and isolate quadratic characters |
| Weight two | [WeightTwoFormula.lean](WeightTwoFormula.lean) | Prove the exact divisor formula for every level and character |
| Orbit lifts | [OrbitLifts.lean](OrbitLifts.lean) and [EllipticCycles.lean](EllipticCycles.lean) | Count the elliptic and parabolic cycles that contribute to each character |
| Weight-two periods | [Periods.lean](Periods.lean) and [Cyclotomic.lean](Cyclotomic.lean) | Prove equality of individual dimensions for characters with the same kernel |
| Kernel multiplicities | [Inversion.lean](Inversion.lean) | Isolate the sum of the multiplicities with one prescribed kernel at every weight |
| Weight shift | [WeightShift.lean](WeightShift.lean) | Reduce the all-weight statement to initial weights and dimensions modulo the discriminant |
| Fourier coefficients at cusps | [CuspJets.lean](CuspJets.lean) | Identify the discriminant quotient with the image of a finite list of coefficient functionals |
| Cusp stabilizers | [CuspStabilizer.lean](CuspStabilizer.lean) and [SingularCusps.lean](SingularCusps.lean) | Determine the permitted Fourier modes and count singular cusps from the conductor |
| Cusp constant terms | [BoundaryValues.lean](BoundaryValues.lean) and [EisensteinBoundary.lean](EisensteinBoundary.lean) | Interpolate arbitrary values at singular cusps and compute the codimension of the cusp space in every compatible weight at least three |
| Elliptic fixed points | [EllipticOrder.lean](EllipticOrder.lean) | Relate the vanishing order of an analytic cusp form to the stabilizer character |
| Reduction in weight | [JetBound.lean](JetBound.lean) and [InitialWeights.lean](InitialWeights.lean) | Bound the quotient by the index and reduce the uniform formula to weights 2 through 26 |
| Weight-two Eisenstein series | [WeightTwoShift.lean](WeightTwoShift.lean) | Reduce the required initial range further to weights 2 through 16 |
| Dual weight and Riemann–Roch | [DualWeight.lean](DualWeight.lean) and [RiemannRoch.lean](RiemannRoch.lean) | Compute the exceptional term and apply function-field Riemann–Roch to specified section spaces |
| Higher-weight character descent | [QuerDescent.lean](QuerDescent.lean) and [OddDescent.lean](OddDescent.lean) | Invert the ordinary intermediate-level formula in both parities |
| Galois conjugacy at small orders | [SmallOrderDescent.lean](SmallOrderDescent.lean) | Prove equality of dimensions in every weight for common kernels of character order 1, 2, 3, 4 or 6 |
| Galois conjugacy in all orders | [RationalDescent.lean](RationalDescent.lean) | Derive equality of dimensions for conjugate characters from a rational Fourier basis and rationality of its diamond translates |
| Character sums and bounds | [CharacterSum.lean](CharacterSum.lean) and [DimensionBounds.lean](DimensionBounds.lean) | Sum the arithmetic expressions over characters trivial on an intermediate subgroup and recover individual equalities from upper bounds and a total lower bound |
| Algebraic modular functions | [FrickeField.lean](FrickeField.lean) and [HigherDivisor.lean](HigherDivisor.lean) | Represent ratios by fractions in the Fricke field and prove the dual divisor has negative degree |
| Local orders of fractions | [FrickeOrder.lean](FrickeOrder.lean) | Relate the meromorphic order at every interior point and the Fourier order at infinity to normalized algebraic place orders |
| Valence with character | [CharacterValence.lean](CharacterValence.lean) | Sum the interior and fractional cusp orders of a nonzero form at Γ₀(N) and compute their total from the weight and index |
| Full-level Fricke genus | [FrickeGenus.lean](FrickeGenus.lean) | Identify the algebraic genus of the Fricke field at N ≥ 2 with the dimension in weight two and upgrade the evaluation map on regular differentials to an equivalence |
| Genus and degree on X₀(N) | [FrickeWeightTwo.lean](FrickeWeightTwo.lean) and [FrickeDegree.lean](FrickeDegree.lean) | Descend regular differentials to Γ₀, identify the arithmetic genus at every level, and compute the degree of the j-map |
| Character divisor | [FrickeSectionEquiv.lean](FrickeSectionEquiv.lean) and [FrickeCorrections.lean](FrickeCorrections.lean) | Identify the analytic cusp space with the explicit divisor space on X₀(N) and express its dimension in terms of the local corrections |
| Local contributions to the divisor degree | [FrickeRemainderDegree.lean](FrickeRemainderDegree.lean), [FrickeCuspSum.lean](FrickeCuspSum.lean) and [FrickeEllipticPlaceSums.lean](FrickeEllipticPlaceSums.lean) | Sum the coefficients above ∞, 1728 and 0 from the cusp stabilizers and the elliptic root congruences |
| Boundary at Γ₁(N) | [GammaOneCycles.lean](GammaOneCycles.lean) and [GammaOneBoundary.lean](GammaOneBoundary.lean) | Count the projective cusps and prove that their number is the Eisenstein codimension for both parities at N ≥ 5 and k ≥ 3 |
| Fourier bounds and products | [CharacterSturm.lean](CharacterSturm.lean) and [FourierOrders.lean](FourierOrders.lean) | Use the index of Γ₀(N) in the character Sturm bound and construct independent forms of prescribed leading orders |
| All weights at small levels | [LevelTwo.lean](LevelTwo.lean), [LevelThree.lean](LevelThree.lean), [OddLevelFour.lean](OddLevelFour.lean) and [GenusZeroLevels.lean](GenusZeroLevels.lean) | Compute every character at levels 2, 3, 4 and the principal character at levels 6, 8, 9, 12, 16, 18 |

`finrank_eq_weightTwoDim` proves the dimension of the analytic eigenspace
at weight two by finite coset counts for every complex character.
`finrank_eq_formula_weightTwo` identifies that dimension with the exact
rational divisor sum at every positive level, including imprimitive characters.
In compatible weights at least three and levels at least two, division by a
nonzero form of the same weight and character identifies the analytic cusp
space with a Riemann–Roch space on X₀(N). Its divisor degree comes from the
three fibres of the j-map above ∞, 1728 and 0. The level-one case uses
Mathlib's dimension theorem. The intermediate-level and weight-shift
arguments give independent reductions.
[Divisor calculation](RiemannRoch.md) · [Intermediate levels](IntermediateLevels.md) · [Weight shifts](WeightShift.md)

- [Computing the arithmetic terms](Arithmetic.md)
- [Identifying the analytic dimension](Analytic.md)
- [Descent through intermediate levels](IntermediateLevels.md)
- [Weight two from finite coset actions](WeightTwo.md)
- [Galois conjugacy and inversion](CharacterPeriods.md)
- [Raising the weight by twelve](WeightShift.md)
- [Character values at a cusp](Cusps.md)
- [Vanishing at elliptic points](EllipticPoints.md)
- [Divisors and the dual weight](RiemannRoch.md)

Use `import Dimension.Character` for the theorem interface. The existing
`import Dimension` and `import Dimension.Gamma_0` also expose it. From the project
root, `lake build Dimension.Character Dimension.Character.Examples` checks
the proofs and the executable examples. A cubic character modulo 7 gives
dimension 2 in weight 6. The odd character of conductor 4 induced to level
12 gives dimension 6 in weight 5.
[Examples.lean](Examples.lean)

```lean
import Dimension.Character

open WeightTwoCusps WeightTwoCusps.CharacterDimension

example {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K :=
  finrank_eq_cuspDim K k hk

#eval cuspDim 2 (by decide) (CharacterKernel.trivial 54)  -- 4
```
