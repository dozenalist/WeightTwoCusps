# Weight two from finite coset actions

Let `B` be a subgroup of `SL₂(ℤ/Nℤ)` containing the reduction of `-I`, and
let `Γ` be its inverse image in `SL₂(ℤ)`. Write `c(u)` for the number of
cycles of left multiplication by `u` on the left cosets of `B`. Then

$$
2\dim S_2(\Gamma)=2+[\mathrm{SL}_2(\mathbb Z/N\mathbb Z):B]-c(S)-c(ST)-c(T).
$$

1. Enumerate the finite group and its cosets. To decide that two cosets are
   in the same cycle, use exponents below 4, 6 and `N` for `S`, `ST` and
   `T`, respectively. These are periods and need not be minimal.
2. Transfer the cycle counts from the finite group by surjectivity of
   reduction. The elliptic rank identity and the cusp boundary relation
   give the parabolic rank. The real period isomorphism identifies it
   with twice the analytic dimension. These steps prove
   `finrank_weightTwo_comap`. [Genus.lean](Genus.lean)
3. For a nontrivial even quadratic character, take the subgroup whose lower
   left entry is zero and whose lower right entry belongs to the character
   kernel. The dimension on its inverse image is the sum of the two
   dimensions for the principal and quadratic characters. Subtract the
   proved principal dimension to obtain `finrank_eq_quadraticCuspDim`.
   The theorem also handles the principal and odd cases.
   [Quadratic.lean](Quadratic.lean) · [Intermediate.lean](Intermediate.lean)
4. For arbitrary characters, apply the genus computation to each intermediate
   subgroup appearing in kernel inversion. When the character is even, all
   these subgroups contain `-I`. An odd character contributes zero. Invert
   the subgroup indices in parallel to count the characters with this exact
   kernel, and divide the multiplicity sum by this positive count.
   This proves `finrank_eq_weightTwoDim` for every complex character.
   [WeightTwo.lean](WeightTwo.lean) · [Character periods](CharacterPeriods.md)
5. The general evaluator returns zero immediately for an odd character and
   uses the divisor formula for a principal character. For the other
   characters it enumerates supersets of the kernel in the finite
   unit group. To generate a subgroup it adjoins products and inverses until
   the finite table stops growing. It then counts cosets and translation
   orbits in the finite matrix group. Its running time grows
   quickly with the level. The quadratic specialization needs fewer subgroup
   computations. The divisor and elliptic-root evaluator uses smaller sets.
6. Above a base cycle with stabilizer image `D` in the units, the lifts to
   level `H` are counted by the index of `D ⊔ H`. Finite abelian duality
   identifies this index with the number of characters trivial on both
   subgroups. Invert the intermediate genus relations to obtain
   `weightTwo_character_genus` for an individual even character.
   [OrbitLifts.lean](OrbitLifts.lean) · [WeightTwoOrbits.lean](WeightTwoOrbits.lean)
7. A full elliptic cycle has central monodromy. At a fixed coset with
   affine coordinate `x`, the generator has lower-right entry `-x`. The
   two counts therefore give the quadratic and cubic root sums. For
   translation, the admissible orbits are exactly the singular cusps counted
   by the conductor test. Substitution gives `finrank_eq_formula_weightTwo`
   over `ℚ`, and taking the floor gives `finrank_eq_cuspDim_weightTwo`.
   [EllipticCycles.lean](EllipticCycles.lean) · [WeightTwoFormula.lean](WeightTwoFormula.lean)
