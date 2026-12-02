# Identifying the analytic dimension

The analytic space is the simultaneous diamond eigenspace on cusp forms for
`Γ₁(N)`. The theorem `mem_cuspFormsWithCharacter_iff` identifies this with the
usual slash law on `Γ₀(N)` using the character of the lower-right entry.
Finite dimensionality for positive level comes from Tau Ceti's Sturm bound.
[Tau Ceti, diamond operators](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/NumberTheory/ModularForms/DiamondOperators.lean)

1. Use the action of the central matrix `-I` to handle parity mismatch at
   every level. There are no nonzero forms in this case.
2. At weight two the genus relation for each character gives the exact
   rational formula at every positive level. At level one Mathlib also
   computes the rank in every higher even weight, and the odd weights vanish.
   [Weight-two formula](WeightTwoFormula.lean) ·
   [Mathlib, level-one dimension](https://github.com/leanprover-community/mathlib4/blob/v4.35.0/Mathlib/NumberTheory/ModularForms/LevelOne/DimensionFormula.lean)
3. In compatible weights at least three, the constant term at a cusp can
   be nonzero precisely when the character is trivial on its parabolic
   stabilizer. Prescribe values at the singular cusps, extend equivariantly
   to integral matrices, and interpolate using the primitive residue-class
   Eisenstein series at principal level. Their span meets the cusp forms
   trivially, so the slash transformation of the boundary values implies
   the same transformation for the interpolating form. The constant-term
   map on the character space is therefore onto, with the cusp forms as its
   kernel. Its rank is the conductor-restricted cusp sum `cuspTerm K.contains`.
   [Boundary values](BoundaryValues.lean) · [Eisenstein interpolation](EisensteinBoundary.lean) ·
   [Tau Ceti, principal-level Eisenstein series](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/NumberTheory/ModularForms/EisensteinSeries/Congruence.lean)
4. At every compatible weight `k ≥ 3` the boundary computation supplies a
   nonzero modular form `A` of the given character. Division by `A` gives
   `frickeCuspSectionsEquiv`, a linear equivalence between the analytic cusp
   space and a Riemann–Roch space on X₀(N). For the inverse, represent a
   rational section as `P/Q`. Its divisor bounds ensure that `AP/Q` extends
   holomorphically across each interior zero of `Q` and vanishes at every cusp.
   [Reference form](HigherDivisor.lean) · [Section equivalence](FrickeSectionEquiv.lean)
5. At levels `N ≥ 2`, the divisor degree is determined by the fibres over the
   cusp and the two elliptic values of j. Fourier orders detect the character
   on the primitive cusp translations. At the elliptic points the leading
   Taylor coefficient detects the character on the stabilizer. After summing
   these contributions, the complementary divisor has negative degree for
   `k ≥ 3`. Riemann–Roch gives the dimension of the analytic space. The theorem
   `finrank_eq_formula` combines this calculation with the weight-two,
   level-one and parity cases.
   [Divisor degree and local contributions](RiemannRoch.md) · [General theorem](General.lean)
