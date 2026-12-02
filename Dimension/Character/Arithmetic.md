# Computing the arithmetic terms

For a positive level `N`, supply a boolean function on `ZMod N` and prove
that on units it tests `χ(u) = 1`. This is the `CharacterKernel χ` interface.
The principal character has executable kernel data at every level. Abstract
characters also admit kernel data by classical choice. For evaluation, the
test must have executable content.

The constructor `ofExponents` accepts a multiplicative homomorphism from the
units to exponents modulo `m`. The theorem `exists_exponents` proves that every
complex Dirichlet character has such a presentation with `m = φ(N)`.
The constructor `ofIntValued` handles integer-valued characters directly,
and `changeLevel` induces kernel data along a divisor of the level.
[Input.lean](Input.lean)

1. Check `χ(-1) = (-1)^k`. The test only needs the kernel because the value at
   minus one squares to one. Return zero when the parity differs.
2. Compute the index term as the product of `N` with `1 + 1/p` over its
   distinct prime divisors. Compute the weight-two constant by testing that
   the character is trivial on all units.
3. Enumerate the roots of `a² + 1` and `a² + a + 1` modulo `N`. In the first
   sum an even character takes the values 1 and −1. Its coefficient vanishes
   in odd weight. In the second sum pair `a` with `-1-a`, which equals its
   inverse on these roots. The average is 1 on the kernel and −1/2 off it.
   The sum proof also applies to fixed points of this involution.
4. For each divisor `d` set `g = gcd(d, N/d)`. Count `φ(g)` when the character
   is trivial on the kernel of reduction to units modulo `N/g`. By Mathlib's
   conductor theorem this is equivalent to `g ∣ N / χ.conductor`. In
   particular an imprimitive character keeps its given level in this sum.
5. Combine the terms over `ℚ`. The theorem `formula_eq_cohenOesterle`
   compares the result in `ℂ` before taking its natural-number floor.
   A dimension proof should establish equality to this rational expression
   before passing to `cuspDim`. Taking a floor alone cannot establish
   nonnegativity or integrality.

The notation and the conductor-restricted divisor sum follow Theorem 2.3.
[Jordi Quer, *Dimensions of spaces of modular forms for ΓH(N)*](https://www.impan.pl/shop/en/publication/transaction/download/product/82407)
