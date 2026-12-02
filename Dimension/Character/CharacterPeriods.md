# Galois conjugacy and inversion in weight two

The intermediate-group dimension sums all characters trivial on a subgroup.
For a cubic character, for example, its kernel does not distinguish the
character from its inverse. Recovering an individual dimension requires a
proof that characters with the same kernel occur equally often.

1. On `Γ₁(N)`, send a pair of weight-two cusp forms `(f,g)` to the complex
   parabolic homomorphism `P(f) + conj(P(g))`. The real period injection
   applied to `f+g` and `i(f-g)` proves injectivity. The real period
   dimension formula and a common integral basis prove surjectivity.
   [Periods.lean](Periods.lean) · [Period descent](../Periods/Descent.lean)
2. Show that a diamond operator on a form conjugates the argument of its
   period. Restrict the period isomorphism to the two spaces with characters
   `α` and `α⁻¹`. Tau Ceti's conjugation of cusp forms identifies their
   dimensions, so the complex parabolic space with character `α` has twice
   the complex dimension of the cusp-form space with that character.
   [Tau Ceti, conjugation](https://github.com/TauCetiProject/TauCeti/blob/040e460d13a512f97280ca701265d75f71114490/TauCeti/NumberTheory/ModularForms/Conjugate.lean)
3. Applying a field automorphism of `ℂ` to the values of a parabolic
   homomorphism conjugates its character. Finite abelian duality shows that
   characters with equal kernels are coprime powers of one another. Realize
   that power on a cyclotomic field and extend the automorphism to `ℂ` by a
   transcendence basis and algebraic closure. This proves equality of the
   analytic dimensions in weight two. [Cyclotomic.lean](Cyclotomic.lean)
4. Invert the intermediate-group dimension sums on the finite subsets of
   the unit group. Invert the subgroup indices on the same subsets to count
   all complex characters with that kernel. The supplied character proves
   that the count is positive. Both inversions use integers. The numerator
   is proved to be the denominator times the individual analytic dimension.
   [Inversion.lean](Inversion.lean) · [WeightTwo.lean](WeightTwo.lean)
5. Enumerate the subgroups and cosets using decidable tables. All analytic
   equivalences and choices of field automorphisms occur in the correctness
   proof. Executing `weightTwoDim` uses the finite kernel table alone.
   [FiniteSubgroups.lean](FiniteSubgroups.lean)
