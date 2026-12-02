# Raising the weight by twelve

Multiplication by the discriminant sends a cusp form of weight `k` to one of
weight `k+12`. The discriminant has trivial character and has no zeros in the
upper half-plane. These facts give a character-preserving injective linear map.
The general dimension theorem determines the increments below for every
positive level and character. The discriminant and Fourier coefficient
arguments also give independent criteria for propagating dimension identities
from finitely many initial weights. [WeightShift.lean](WeightShift.lean) ·
[General formula](General.lean)

1. Compute the change on the arithmetic side before taking a floor. The
   elliptic coefficients and the parity test are periodic modulo twelve.
   At compatible parity the increase is `ψ(N)`, except that the step from
   weight two for the principal character has increase `ψ(N) - 1`.
   At incompatible parity both values are zero.
2. On the analytic side, the increase in dimension equals the dimension of
   the target modulo the range of multiplication by the discriminant. Apply
   the dimension theorem for a quotient and use the proved injectivity.
3. The theorem `finrank_eq_formula_iff_initial_and_quotient` reduces the
   problem to two statements. Compute the analytic dimension at weights 2
   through 13 inclusive. For every weight at least two compute the dimension
   of `discriminantQuotient`.
4. The theorem `discriminant_order_at_width` gives order `w` for the
   discriminant at any positive integer period `w`. Use the common
   principal period `N` for every translate. The theorem
   `mem_range_mulDiscriminant_iff_coeff` proves that a form lies in the
   image precisely when coefficients zero through `N` of every translate
   vanish. In the reverse direction the divided function is holomorphic on
   the upper half-plane, and its extra zero in each cusp coordinate makes
   the quotient tend to zero there. [CuspJets.lean](CuspJets.lean)
5. Translates whose matrices agree modulo `N` give the same Fourier
   expansion. Collect the coefficients in one complex linear map indexed
   by `SL₂(ℤ/Nℤ) × Fin (N+1)`. Its kernel is exactly the discriminant
   image. The theorem `finrank_eq_formula_iff_initial_and_jets` gives the
   resulting reduction of the dimension formula.
6. Sum the first `N` positive Fourier coefficients at one representative of
   each right coset of `Γ₀(N)`. Left multiplication by `Γ₀(N)` multiplies the
   sum by the character. Right translation by `T` acts on the individual
   coefficient rows by the distinct roots of unity `exp(2πi m/N)` for
   `1 ≤ m ≤ N`. Independence of the eigenspaces recovers each row from the
   translated sums. These coset data have the same kernel as the full jet
   map. Consequently every weight increment is at most the index `ψ(N)`.
   [JetBound.lean](JetBound.lean)
7. Multiply by the normalized Eisenstein series `E₁₂`. It tends to one at
   each level-one cusp translate, so it preserves the criterion for
   divisibility by the discriminant in both directions. The induced map
   between successive discriminant quotients is injective. Along each
   residue class modulo twelve the increments therefore never decrease.
8. Once a compatible-parity increment reaches `ψ(N)`, the index bound
   forces every later increment in that residue class to equal `ψ(N)`.
   The exact arithmetic formula predicts that value starting at weight
   three, and predicts one less at weight two for the principal character.
   The theorem `finrank_eq_formula_iff_through_twentySix` shows that proving
   the exact rational formula at weights 2 through 26, for a fixed level
   and character, suffices for all higher weights. Weight 26 tests the
   step from 14 to 26 after the exceptional step from 2 to 14.
   [InitialWeights.lean](InitialWeights.lean)
9. At a level greater than one choose a prime divisor `p`. The weight-two
   form `E₂(z) − pE₂(pz)` has constant term `1 − gcd(c,p)²/p` at the
   cusp with lower coordinate `c`. This value is nonzero since a prime
   cannot be a square. Multiplication by this form injects the quotient at
   weight `k` into the quotient at `k+2`. Thus the increments at weights
   three and four determine all later increments of the same parity as
   soon as they attain the index. The initial range through weight sixteen
   contains both steps from 3 to 15 and from 4 to 16. The level-one theorem
   supplies the case where the level has no prime divisor.
   [WeightTwoShift.lean](WeightTwoShift.lean) ·
   [Tau Ceti, weight-two constant terms](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/NumberTheory/ModularForms/EisensteinSeries/WeightTwo/ConstantTerm.lean)

For a specific level and character, `finrank_eq_cuspDim_of_weights_through_sixteen`
accepts those initial rational identities and returns the natural-number
dimension theorem at any requested weight. Only the compatible-parity
identities enter this reduction. The weight-two identity follows from periods,
and the higher-weight identities follow from the character divisor. For a nonprincipal
even character there is no exceptional term in the step from 2 to 14. If
weight 14 has the predicted dimension, this step attains the index. The
injection from the quotient at weight 2 to the quotient at weight 4 then
forces the step from 4 to 16 to attain the index as well. Thus the six even
weights from 4 through 14 suffice in this case.
[WeightTwoFormula.lean](WeightTwoFormula.lean)
