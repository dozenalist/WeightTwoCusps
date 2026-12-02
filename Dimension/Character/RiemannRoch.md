# Divisors and the dual weight

For compatible parity, the index, elliptic and cusp terms give a rational
number `eulerTerm`. For every positive level and `k ≥ 2`, the dimension formula
and the dual-weight computation give

$$
\dim S_k(\Gamma_0(N),\chi) -
\dim M_{2-k}(\Gamma_0(N),\chi^{-1}) = \operatorname{eulerTerm}(k,\chi).
$$

1. Compute the second dimension. Negative-weight modular forms vanish.
   Weight-zero forms are constant, with the entire space in the principal
   character and all other character spaces zero. This proves
   `finrank_dualWeightSpace` at positive level for every `k ≥ 2`.
   The contribution is one exactly when `k = 2` and `χ = 1`.
   [DualWeight.lean](DualWeight.lean)
2. Fix a function field of a curve over `ℂ`, a nonzero differential with
   canonical divisor `C`, and a divisor `D`. Given identifications of the
   two analytic spaces with `L(D)` and `L(C-D)`, respectively,
   `eulerCharacteristic_eq_of_divisor` applies the imported function-field
   Riemann–Roch theorem and gives the difference as `deg(D) + 1 - g`.
   The function-field theorem is part of the extraction from Anthropic's
   `fermats-last-theorem` at revision `6e837e7`.
   [RiemannRoch.lean](RiemannRoch.lean) · [Imported theorem](../FLT/P2M/Sol/S_AlgebraicCurve_functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver.lean) · [Provenance](../FLT/README.md)
3. In compatible weight at least three choose a nonzero modular form
   `A` with the given character. Dividing a second form `f` by `A`
   gives an invariant function. The theorem
   `exists_frickeFraction_of_modForm_ratio` represents the ratio in
   the fraction field of the Fricke ring. One obtains the numerator and
   denominator from the weakly holomorphic functions `f A¹¹/Δᵏ` and
   `A¹²/Δᵏ`. The local stabilizer rules at the cusps and elliptic
   points describe the allowed orders.
   [Fricke fractions](FrickeField.lean) · [Cusps](Cusps.md) · [Elliptic points](EllipticPoints.md)
   The meromorphic order of each fraction at an interior point, and its
   Fourier order at infinity, is a positive multiple of its normalized place
   order. The valence formula with character gives the total weighted
   vanishing order `k ψ(N)/12`, including the fractional orders at cusps.
   [Comparison of orders](FrickeOrder.lean) · [Character valence](CharacterValence.lean)
4. The Γ₀-fixed Fricke field has genus `gamma0Dimension N`. Pullback and
   descent identify its regular differentials with all analytic weight-two
   cusp forms on Γ₀(N). Its j-map has degree the index of Γ₀(N), and its
   poles correspond to the arithmetic cusp classes.
   [Differential descent](FrickeWeightTwo.lean) · [Degree of j](FrickeDegree.lean) · [Cusp places](FrickeCuspCount.lean)
5. Put `n = φ(N)`, `m = 12n`, and `H_f = f^m / Δ^(kn)`. Let `C` have coefficient `knw−1` at each
   pole of j of order `w` and coefficient zero elsewhere. The map
   `f ↦ f/A` identifies the analytic cusp space with `L(D)` for
   `D = floor((C + div(H_A))/m)`, with the floor taken at each place.
   Its proof uses the strict cusp inequality for `H_f` at every pole of j.
   Conversely, a rational section has a representation `P/Q` by two
   holomorphic forms on Γ₀(N). The inequalities on its divisor make
   `AP/Q` holomorphic on the upper half-plane and vanishing at each cusp.
   [Section equivalence](FrickeSectionEquiv.lean) · [Holomorphic fractions](FrickeHolomorphicFractions.lean) · [All-place estimate](FrickePlacesCharacter.lean)
6. The degree identity is `m deg(D) = deg(C) − deg(R)`, where `R` consists
   of the least nonnegative remainders of `C + div(H_A)` modulo `m`.
   Changing `A` changes its principal divisor by a multiple of `m`, preserving
   these remainders. At an ordinary interior point the coefficient is zero.
   Over ℂ every place has degree one, so `deg(R)` is the sum of the coefficients
   above ∞, 1728 and 0.
   [Floors and degrees](DivisorFloor.lean) · [Ordinary points](FrickePlacesOrdinary.lean) · [Degree partition](FrickeRemainderDegree.lean)
7. At a cusp, write `w` for its width and `r` for the first nonzero Fourier
   exponent of the translated `A` in the principal coordinate of period `N`.
   The multiplier of the primitive translation is `exp(2πi wr/N)`. If the
   multiplier is one, the strict cusp condition gives `R(v) + 1 = m`.
   For a nontrivial multiplier, reflection of the cusp changes its exponent
   modulo `N` to its negative. The two contributions of `R(v) + 1` then
   sum to `m`, including when reflection fixes the cusp. Hence the sum of
   `(R(v) + 1)/m` over all cusps is half the sum of the total cusp count and
   the singular cusp count `cuspTerm K.contains`.
   [Fourier multiplier](CuspFourierMultiplier.lean) · [Cusp sum](FrickeCuspSum.lean)
8. Above 1728 the stabilizer acts through `S`, and above 0 it acts through
   `ST`. Full-length cycles contribute zero. Fixed cosets correspond to the
   roots of `x²+1` and `x²+x+1` respectively. At a fixed coset the coefficient
   divided by `m` is the least residue of the Taylor order divided by the
   stabilizer order (two or three). The character determines this residue,
   and pairing the roots gives

   $$
   \sum_{v\mid 1728}\frac{R(v)}{m}=\frac{e_2}{4}-\gamma_4(k)\nu_2(\chi),
   \qquad
   \sum_{v\mid 0}\frac{R(v)}{m}=\frac{e_3}{3}-\gamma_3(k)\nu_3(\chi).
   $$

   Here `e₂` and `e₃` count the elliptic fixed cosets and `ν₂` and `ν₃` are
   their character sums. [Taylor orders](FrickeEllipticOrders.lean) ·
   [Root pairing](FrickeEllipticCorrections.lean) · [Sums over places](FrickeEllipticPlaceSums.lean)
9. The three local sums yield `deg(D) + 1 − g = eulerTerm k K.contains`.
   At `k ≥ 3` this gives `deg(D) > 2g − 2`, so the complementary
   Riemann–Roch space vanishes. Combining Riemann–Roch with the section
   equivalence gives `finrank_eq_formula` in the compatible higher-weight
   case at `N ≥ 2`. [Arithmetic identity](FrickeCorrections.lean) ·
   [Nonspeciality](HigherDivisor.lean) · [General theorem](General.lean)

## An alternative dimension comparison

For an upper bound it suffices to inject the analytic space into `L(D)`
of the prescribed degree. Equality follows if the sum of all those upper
bounds is a lower bound for the whole cusp space on `Γ₁(N)`. The sum
of the proposed dimensions is computed unconditionally by
`twelve_mul_sum_formula`. The upstream FLT repository also constructs
independent forms giving the corresponding whole-space lower bound for
modular forms when `N ≥ 5` and `k ≥ 3`. In that range every projective cusp
contributes one independent constant term for Γ₁(N). The theorem
`finrank_eq_formula_of_initial_upper_bounds` uses this codimension and the
upstream independent-family statement to reduce all weights to individual
cusp-space upper bounds in weights 3 through 16.
[Character sum](CharacterSum.lean) · [Dimension comparison](DimensionBounds.lean) ·
[Boundary at Γ₁(N)](GammaOneBoundary.lean) ·
[Upstream independent family](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_ModularForm_exists_linearIndependent_gamma1_dimFormula_le_card.lean)
