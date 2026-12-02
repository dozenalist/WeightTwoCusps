# Vanishing at elliptic points

The lower-right entry of an elliptic stabilizer acts on the first nonzero
Taylor coefficient of a form. This gives a local condition on the order
of vanishing in the upper half-plane.

1. At a fixed point of a holomorphic map `G`, write a nonzero holomorphic
   germ as $F(z)=(z-p)^m a(z)$ with $a(p)\ne0$. If
   $F(G(z))=D(z)F(z)$, divide by $(z-p)^m$ off the fixed point and take
   the limit. The result is $G'(p)^m=D(p)$.
2. Apply this to a nonzero cusp form and an integral matrix
   $\gamma=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$
   in $\Gamma_0(N)$ fixing $\tau$. The slash law gives
   $D(\tau)=\chi(d)(c\tau+d)^k$. The derivative of the Möbius map
   is $(c\tau+d)^{-2}$. Consequently its local order $m$ satisfies
   $(c\tau+d)^{-2m}=\chi(d)(c\tau+d)^k$.
   The order is finite by the identity theorem on the upper half-plane.
   [EllipticOrder.lean](EllipticOrder.lean)
3. For the character divisor, pass from this order to the order in the
   quotient coordinate at each point with projective stabilizer of order
   two or three. Relate the sum of the resulting fractional orders to
   the elliptic root sums in the arithmetic expression. The root sums
   have been formalized, and the passage to the divisor degree remains
   part of the geometric comparison.
   [Arithmetic expression](Formula.lean) · [Riemann–Roch steps](RiemannRoch.md)
