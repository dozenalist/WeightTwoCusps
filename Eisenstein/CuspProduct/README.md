# When is an Eisenstein product cuspidal?

For modular forms $f$ and $g$ of weights $k$ and $l$ on the same arithmetic subgroup,
their product is cuspidal **if and only if at every cusp at least one of the two
constant terms is zero**. Different factors can vanish at different cusps.
On $\Gamma_1(N)$ with nebentypus characters $\chi$ and $\psi$, the resulting
cusp form has weight $k+l$ and character $\chi\psi$ at level $N$.

## Using the constructor

```lean
import Eisenstein.Tactic.CuspProduct
open WeightTwoCusps WeightTwoCusps.Eisenstein TauCeti.EisensteinSeries

example {N : ℕ} [NeZero N] (a b : CharIndex N 3) (h : DisjointCuspSupports a b) :
    cuspFormsWithCharacter 6 (indexCharacter a * indexCharacter b) :=
  productCuspForm a b
```

`productCuspForm` uses TauCeti's normalized, level-raised character series
`CharIndex.form`, whose construction requires both factor weights to be at least
three. The result lies in `cuspFormsWithCharacter`. Its value at $z$ simplifies
to the product of the two Eisenstein values by `productCuspForm_apply`.
For concrete indices the same call computes `DisjointCuspSupports` directly.
For factors originally indexed at different levels, use `indexAtLevel N left`
and `indexAtLevel N right` at a common multiple $N$. For a named target character
use `productCuspFormAtCharacter left right χ` and supply `hχ` if identification
of the product character requires a separate equality. Its default tactic
`eisenstein_product_character` simplifies the raised characters. For instance,
the two weight-three level-four factors in the tests give the trivial target
character automatically. A nonzero product has
a unique diamond eigencharacter, so this identification is necessary.

For the weight-two correction $E_2(z)-tE_2(tz)$, use
`correctedProductCuspForm t a`. The correction vanishes at a cusp of denominator
$c$ exactly when $\gcd(c,t)^2=t$. At level nine, the weight-four series with
both character moduli equal to three can have a nonzero constant only at
denominator divisor three. The correction with $t=9$ vanishes there, so the
product is cuspidal of weight six. [CorrectedExample.lean](CorrectedExample.lean)

Two weight-two corrections have a cuspidal product exactly when one has index
one and is identically zero. This follows already from their constants at
infinity. [WeightTwo.lean](WeightTwo.lean)

## Linear combinations

Import `Eisenstein.CuspProduct.Combination` and use `cuspFormOfProductSum χ`
with a list of scalar and modular-product pairs. The result type fixes the level
and total weight. For example, the level-one weight-twelve vector uses two
different weight splits and has cancellation between its two constant terms.

```lean
import Eisenstein.CuspProduct.Combination
import Eisenstein.LevelOneDelta

open WeightTwoCusps WeightTwoCusps.Eisenstein WeightTwoCusps.Eisenstein.LevelOne

noncomputable example : cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) :=
  cuspFormOfProductSum _ [
    (200 / 3, (levelOneE 4 (by decide)).mul (levelOneE 8 (by decide))),
    (-147, (levelOneE 6 (by decide)).mul (levelOneE 6 (by decide)))]
```

`eisenstein_sum_character` checks the target character and uses closure under
scalar multiplication and addition. `eisenstein_sum_cuspidal` expands the
constant term at an arbitrary cusp by linearity and the product rule. It can
use disjoint supports for indexed products, local formulas for cusp constants,
and period-one Fourier constants at level one. For further cases supply a
character proof via `hχ := …` or an all-cusp cancellation proof via `hc := …`.
The simp lemma `cuspFormOfProductSum_coe` recovers the exact
`productCombination` of the underlying functions in the input order.

For a nontrivial character, `cuspFormOfProductSumAtRepresentatives` accepts cancellation
at an explicit family of cusp matrices. `CoversSingularCusps` checks that every cusp
where the character permits a nonzero constant has a representative in the family.
For Conrey 3 at level 8, `![1, ModularGroup.S]` suffices. Lean verifies coverage by
`unfold CoversSingularCusps` followed by `decide +kernel`. The remaining two identities
are the weighted sums of the product constants at infinity and at zero.
[Finite cusp criterion](CuspRepresentatives.lean) · [Coverage tests](Tests.lean)

## Proof

1. Translate each form by a matrix $\gamma\in\mathrm{SL}_2(\mathbb Z)$ and take
   the limit at infinity. The slash action on a product adds the weights, and
   the limit is the product of the limits. TauCeti's all-cusp criterion and the
   absence of zero divisors in $\mathbb C$ give `mul_mem_cuspFormSubmodule_iff`.
   One common nonzero cusp rules out cuspidality. A square is cuspidal exactly
   when its factor is cuspidal. Since an indexed series is nonzero and belongs
   to the Eisenstein subspace, its square is never cuspidal.
   [Vanishing.lean](Vanishing.lean) · [Square.lean](Square.lean)
2. Write $u,v$ for the two character moduli in a `CharIndex`, $t$ for its dilation
   and $c$ for the absolute denominator of a cusp. At infinity take $c=0$.
   Set $m=\gcd(c,t)v$. TauCeti's constant-term formula shows that a nonzero
   constant requires $m\mid c$ and $\gcd(c/m,u)=1$. The first condition comes
   from the divisibility branch of the formula. The second follows because a
   Dirichlet character vanishes on nonunits. [Explicit.lean](Explicit.lean)
3. Put $d=\gcd(c,N)$. Since $tuv\mid N$, replacing $c$ by $d$ preserves
   $\gcd(c,t)$ and $m\mid d$. Now $d/m\mid c/m$, so the coprimality condition
   descends as well. Thus it suffices to enumerate the **divisors of $N$** and
   check that none satisfies both factors' conditions. This is the kernel-checked
   test `DisjointCuspSupports`. A separate proof of cuspidality can be passed
   as `hcusp`. [Support.lean](Support.lean)
4. A diamond operator acts on each factor by its own character value.
   Multiplication gives the product character on the output cusp form.
   For bundled factors of arbitrary integer weights, use
   `cuspProductOfForms f g χ ψ`. It can use character memberships and an
   all-cusp constant-term proof from the local context. [Character.lean](Character.lean)

At level four, the two weight-three indices with the primitive odd character
in opposite positions give a weight-six cusp form with trivial character.
Lean verifies its coefficient of $q$ is $-1/4$. Squaring the factor whose
constant term at infinity is zero gives a noncuspidal form. [Tests.lean](Tests.lean)

Run `lake build Eisenstein Eisenstein.CuspProduct.Tests Eisenstein.CuspProduct.CorrectedExample`
to check the library and both examples.
