# Eisenstein series and cusp bases

Import `Eisenstein` for character Eisenstein series, coefficient tactics and
cusp bases. The [cusp basis guide](CuspBasis/README.md) covers `cusp_basis`,
`@[cusp_basis_simps]`, reconstruction and the proof of correctness. For a
positive level and a valid Conrey label, `Search.basis` always succeeds in
weights at least three. Weight two is supported when the search succeeds.

## Fourier normalization

Open `WeightTwoCusps.Eisenstein` and `UpperHalfPlane`. The function
`series k ψ φ t hpar` takes a positive weight, Dirichlet characters modulo
$u$ and $v$, a positive dilation $t$, and a proof of
$\psi(-1)\phi(-1)=(-1)^k$. Write $q=\exp(2\pi i z)$. For $m>0$ the
coefficient of $q^{tm}$ is

$$
a_{tm}=\sum_{d\mid m}\psi(m/d)\phi(d)d^{k-1}.
$$

All other positive coefficients vanish. In particular $a_t=1$. Dilation
substitutes $q^t$ for $q$ and preserves the constant term

$$
a_0=-\mathbf 1_{u=1}\frac{B_{k,\phi}}{2k}
    -\mathbf 1_{k=1,\ v=1}\frac{B_{1,\psi}}{2}.
$$

The generalized Bernoulli sum uses representatives $1,\ldots,v$, so the
zero class contributes at the endpoint $1$. Swapping the characters in
weight one preserves the whole series. [Fourier.lean](Fourier.lean) proves
`qExpansion_series` and `qExpansion_series_coeff` by absolute convergence
on the open unit disc and uniqueness of the analytic expansion at zero.

* `ofCharacter k χ hχ` takes $\psi=1$ of modulus one, $\phi=\chi$ and $t=1$.
  `eisensteinSeries k χ` accepts an integer weight. At weight zero it is one
  for the principal character and zero otherwise. Negative weights and
  incompatible parity give zero.
* `complementaryCharacterForm χ hk` places $\chi$ on $m/d$ in weight at
  least three. For the principal character modulo four in weight four the
  coefficient at degree four is $64$, while `ofCharacter` gives $1$.
* `productFactor k α β t` uses $\phi=\alpha$ and $\psi=\beta$. The search
  uses primitive characters with $tuv\mid N$ and multiplies their induced
  characters at level $N$. For the modulus-one pair in weight two, write
  $G=-E_2/24$. The raw series is $G(tz)$ and the modular factor is
  $G(z)-tG(tz)$. This is $-1/24$ times TauCeti's `correctedE2 t`.

For $k\ge3$ and primitive $\phi$, `series_eq_raised` identifies the series
with TauCeti's raised modular form at every admissible level. The
[Bernoulli identity](Bernoulli.lean) supplies the constant term, and
[ModularForm.lean](ModularForm.lean) combines it with the positive
coefficients. The [weight-two identity](WeightTwo.lean) and
[weight-one construction](TorsionWeightOneRealization.lean) supply the
low-weight factors.

## Coefficients in Lean

```lean
import Eisenstein

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane

example : (qExpansion 1 ModularForm.E₄).coeff 6 = 60480 := by
  eisenstein_coeff

example : (qExpansion 1 (TauCeti.EisensteinSeries.correctedE2 54)).coeff 54 = -1584 := by
  eisenstein_coeff
```

Mathlib's `ModularForm.E₄` has constant term one. Its degree-six coefficient
is $240$ times the corresponding coefficient $252$ of the series above.
`eisenstein_coeff` uses prime-power formulas and multiplicativity. For
character values, supply hypotheses or a table with
`eisenstein_coeff [tab.apply_nat, tab]`. A theorem `h` about `first_coeffs m f`
covers degrees $0,\ldots,m-1$. Use `eisenstein_coeff using h` for an entry
or a shorter prefix and `eisenstein_coeff extending h` to increase precision.
See the [coefficient tests](Tactic/Tests.lean).

## Generate a basis as JSON

Run the [Lean script](scripts/product_basis.lean) from the repository root.

```sh
lake build Eisenstein.CuspBasis.Search
lake env lean --run Eisenstein/scripts/product_basis.lean 1 12 1 4 --ordinary-only
```

The arguments are level, weight, optional Conrey label (default `1`) and
optional **last degree** (default the Sturm bound). The final flag disables
Hecke translates. The example returns

$$
\Delta=\tfrac{200}{3}G_4G_8-147G_6^2
      =q-24q^2+252q^3-1472q^4+\cdots,
$$

where each $G_k$ has first coefficient one. `coordinates` gives each basis
vector as a list of one-based product indices paired with scalars.
`prefixes` starts at degree zero. A scalar is a list of rational coefficients
in ascending powers of $\exp(2\pi i/m)$, where $m$ is `field_order`. Each
rational is a pair of numerator and denominator strings, and `[]` represents zero.
