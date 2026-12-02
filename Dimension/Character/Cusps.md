# Character values at a cusp

There are two calculations. The Fourier calculation identifies the permitted
coefficients at an individual cusp. The stabilizer calculation counts the
cusps at which the character permits a constant term.

1. For a representative `γ = [a,b;c,d]`, use the common period `N` for
   `f | γ`. Translating by `Tʷ` multiplies its coefficient of degree
   `m` by $\exp(2\pi i m w/N)$. Left multiplication by a matrix in `Γ₀(N)`
   multiplies the coefficient by the character of its lower-right entry.
   Applying both identities to `γ Tʷ γ⁻¹` gives the selection rule
   $\chi(1+wac) = \exp(2\pi i m w/N)$ for every nonzero coefficient at the
   primitive positive width `w = N/gcd(N,c²)`. This includes infinity
   and does not require a primitive character. [CuspStabilizer.lean](CuspStabilizer.lean)
2. Model a lift of a `Γ₀(N)` cusp by the translation orbit on
   `Γ₁(N)` cosets before adjoining the central sign. The diagonal unit
   fixes a lift exactly when it is one modulo both `d` and `N/d`, where
   `d` is the gcd of the level and the lower coordinate of the column.
   The simultaneous modulus is their least common multiple.
3. The character is trivial on this group precisely when its conductor
   divides `lcm(d,N/d) = N/gcd(d,N/d)`. This condition is invariant under
   changing the cusp representative. At a fixed divisor `d` the cusp
   classification has `φ(gcd(d,N/d))` labels. Counting the labels with
   trivial stabilizer character gives exactly the executable `cuspTerm`.
   [SingularCusps.lean](SingularCusps.lean) · [Cusp classification](../Gamma_0/CuspCount.lean)
4. For the analytic representative `γ`, the left coset convention labels
   its cusp by `γ⁻¹`. A unit fixes the lifted cusp exactly when an integral
   conjugate of a translation has that unit as its lower-right entry.
   These translations are the multiples of the primitive cusp width.
   Testing the character on their generator gives the same singularity
   criterion in the coordinate used for the Fourier coefficients.
   [Parabolic.lean](Parabolic.lean)

The Riemann–Roch calculation also requires the fractional orders at the
cusps with nontrivial multiplier and their contribution to the degree of
the character divisor. [Riemann–Roch steps](RiemannRoch.md)
