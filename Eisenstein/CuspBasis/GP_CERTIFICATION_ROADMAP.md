# Certifying PARI/GP Eisenstein product bases in Lean

## Target theorem

Fix a level $N>0$, an integral weight $k\ge 2$, and a Dirichlet character $\chi$ modulo $N$. Let $P_i$ be the GP product columns realized as modular forms of that weight and character. Column $j$ of the coordinate matrix $C$ represents $F_j=\sum_i C_{ij}P_i$.

| Matrix | Rows | Columns | Entry |
| --- | --- | --- | --- |
| $B$ | Representatives of all singular cusps | Products $i$ | Constant term of $P_i$ at the cusp |
| $A$ | Selected Fourier degrees $n_t$ | Products $i$ | Coefficient of $q^{n_t}$ in $P_i$ |

Prove that **every $F_j$ is cuspidal if and only if $BC=0$**. Given $BC=0$, a checked left inverse $D(AC)=I_d$ and a bound $\dim S_k(N,\chi)\le d$ certify the $d$ vectors as a basis. Expose a lemma identifying each basis entry with its original GP sum.

## Proof order

1. **Prove the matrix theorem for bundled columns.** Certify coverage with `CoversSingularCusps`. Expand $BC$ entrywise using `constantTermAt_modularProductSum` and apply `mem_cuspFormSubmodule_iff_representatives`. Use `qExpansion_productCombination` for $AC$ and `finrank_eq_cuspDim` for the dimension, then apply `productBasisOfDualBound`. [Cusp criterion](../CuspProduct/CuspRepresentatives.lean) · [Basis constructor](../Tactic/Basis.lean) · [Dimension theorem](../../Dimension/Character/General.lean)
2. **Prove the missing factor theorem.** For a primitive character pair of conductors $u,v$, matching weight parity and dilation $t$ with $tuv\mid N$, construct the modular form with the product character raised to level $N$. Prove its underlying function equals `productFactor` in GP’s normalization and derive its cusp constants. Reuse `productFactor_eq_raised` in weights at least three and the conductor-one weight-two correction. Start with weight one, then handle ordinary weight-two character pairs. [Factor definitions](../ProductBasisForm.lean) · [Level-eight constructor](../Weights/3/Levels/8/Characters/3/Basis/Basis.lean)
3. **Connect the GP export.** For ordinary products use `constantTermAt_mul` and Fourier convolution. For split-prime Hecke columns prove the corresponding formulas for `productColumn`. Verify exact entries in a common cyclotomic embedding, preserving GP's one-based product indices and vector order. [Product constants](../CuspProduct/Vanishing.lean) · [GP exporter](../scripts/export_product_bases.gp)

**Acceptance tests.** Recover the two-vector level-four basis and reject a sum whose constants cancel only at infinity. Then use the weight-one theorem to discharge the remaining input to `basisOfWeightOne` at weight three, level eight, Conrey 3. [Level-four basis](../Weights/7/Levels/4/Characters/3/Basis/Basis.lean) · [Level-eight test](WeightThreeTests.lean)

## Running the certificates

```sh
lake build +Eisenstein.CuspBasis.LevelFourEntries +Eisenstein.CuspBasis.InfinityCancellationTests +Eisenstein.CuspBasis.WeightThreeTests +Eisenstein.CuspBasis.PrimitiveFactorTests
```

The level-four certificate checks all eight boundary entries at zero and infinity, all eight Fourier entries at degrees 1 and 2, and both catalogue vectors. The negative example proves nonmembership by evaluating the same modular form at both cusps. Its constant is zero at infinity and $17/983040$ at zero. At level eight the live search certifies its output. A separate regression passes the general primitive factor directly to `basisOfWeightOne` and proves that the resulting basis equals the catalogue basis. [Exact entries](LevelFourEntries.lean) · [Two-vector basis](LevelFourCertificate.lean) · [Negative example](InfinityCancellationTests.lean) · [Live level-eight test](WeightThreeTests.lean) · [General weight-one test](PrimitiveFactorTests.lean)

To rerun the exporter and check the generated level-four basis end to end, use the three-space regression. It also checks nonreal cyclotomic arithmetic at level thirteen and a zero-dimensional example.

```sh
python3 Eisenstein/scripts/test_matrix_export.py --lean-fixture tmp/GPMatrixRegression.lean
lake lean tmp/GPMatrixRegression.lean
```

For another space, export a single record and check the matrices in their common cyclotomic field. These commands use GP and Python 3 on the path.

```sh
python3 Eisenstein/scripts/import_matrix.py --case 4 7 3 -o tmp/GPMatrix.lean
lake lean tmp/GPMatrix.lean
```

The generated module proves `B * C = 0`, `A * C = minor` and `D * minor = 1` by exact arithmetic. For catalogue characters, it also checks coverage of the singular cusps. Its `basis` constructor takes the bundled products, their analytic Fourier and boundary entries, and the dimension bound. The `basis_apply` lemma identifies the resulting vectors with the original GP sums. The generic `basisOfEntries` constructor accepts another presentation of the character and a coverage proof. [Importer](../scripts/import_matrix.py) · [Matrix criterion](Matrix.lean) · [Arithmetic dimension constructor](MatrixDimension.lean)

For catalogue characters, pass `--bundled` to construct the modular products with their target character and prove the dimension bound. The resulting `basisOfBundledEntries` takes two equalities. One identifies the constants of these products at the exported cusps with $B$. The other identifies their Fourier coefficients at the pivot degrees with $A$. Use the entry lemma to recover each original GP sum. The level-four regression supplies both equalities and constructs the basis directly from a fresh export.

Import `Eisenstein.FactorFourier` and `Eisenstein.ProductFactorBoundary` to evaluate a new record. The theorem `qExpansion_primitiveProductColumn_coeff` reduces an entry of $A$ to finite divisor sums and convolution, including at a split Hecke prime. For an ordinary product, `constantTermAt_productColumn_one_of_coe` reduces an entry of $B$ to the two finite factor values and works with a product already transported to the catalogue character. For a Hecke translate, `constantTermAt_splitHeckeColumn` sums the transported constants. [Fourier entries](../FactorFourier.lean) · [Boundary entries](../ProductFactorBoundary.lean) · [Hecke transport](HeckeColumn.lean)

```sh
python3 Eisenstein/scripts/import_matrix.py --bundled --case 13 5 2 -o tmp/Bundled.lean
lake lean tmp/Bundled.lean
python3 Eisenstein/scripts/test_matrix_export.py --bundled-fixture tmp/GPBundledRegression.lean
lake lean tmp/GPBundledRegression.lean
```

For repeated use, import the compiled basis module. GP runs during discovery. In particular, importing `Eisenstein.Weights.«3».Levels.«8».Characters.«3».Basis.Basis` gives the level-eight basis and its `basis_apply` theorem without starting GP. A fresh Windows Lean process took 17.33 s including imports. Within that process, reusing the basis took 12 ms and applying its entry theorem took 9 ms. In a Windows/WSL run with the imports built, the live level-eight declaration took 5.80 s on Lean’s `#time` clock. The standalone GP search took 0.89 s including process startup. For a saved JSON record, the importer also accepts the record on standard input. [Level-eight basis](../Weights/3/Levels/8/Characters/3/Basis/Basis.lean) · [Live timing](WeightThreeTests.lean)

The full GP export preserved the character file and all pre-existing record fields in all 1,280 spaces. Generating and checking the exact polynomial witnesses from those saved records took 31.29 s in Python. To reproduce that arithmetic check after a full export, run `python3 Eisenstein/scripts/test_matrix_export.py --check-catalogue tmp/ep`. The bundled importer also generated modules for all 1,280 records, averaging 0.255 s per space under concurrent load. The four-space bundled regression was compiled in Lean. It identifies the analytic entries at level four. [Catalogue checker](../scripts/test_matrix_export.py)

With the general theorems compiled, the level-eight test elaborated its primitive weight-one factor in 274 ms. In the three-space Lean fixture, the twelve timed scalar declarations each took 1–22 ms on a repeat run. The entire Lean process for that fixture took 112 s on Windows while other builds ran. This includes loading the imports and checking the analytic level-four specialization. The four-space bundled regression took 0.69 s to generate in GP and Python and 109 s to check in a fresh Lean process under the same concurrent load. It also exercises the split-prime branch at $p=5$. [Primitive factor test](PrimitiveFactorTests.lean) · [Level-four specialization](../scripts/cusp_basis/level_four_matrix_test.lean.in)

## Factor coverage

| Factors | Available proof |
| --- | --- |
| Weights at least three | Bundled raised form and finite Bernoulli–Fourier formula for its constant at every integral cusp. [Modularity](../ProductBasisForm.lean) · [Cusp constants](../FactorConstants.lean) |
| Weight two, conductor-one pair | The GP correction and its rational constant at each denominator divisor. [Corrected factors](CuspConstants.lean) |
| Weight two, equal characters of modulus greater than one | Twist the corrected form. The character kills its extra coefficients at multiples of the modulus. [Realization and cusp constants](../OrdinaryWeightTwo.lean) |
| Weight two, ordinary primitive pairs | The regularized torsion series descends with the prescribed character. Its Fourier rows give the twisted divisor sums and the Bernoulli constant in GP’s normalization. A finite sum gives its constant at each integral cusp. [Fourier rows](../TorsionCharacterRows.lean) · [GP factor identity](../TorsionNormalized.lean) · [Cusp constants](../TorsionConstants.lean) |
| Weight one, all primitive pairs of odd product parity | The torsion-point family is holomorphic and modular. Its cotangent rows give the full Fourier expansion, including the constant. Character projection, exchange of the two characters, and dilation identify the GP factor. The normalized boundary is a finite sum of character values, roots of unity and rational numbers. [Modular forms](../TorsionWeightOneModular.lean) · [Fourier coefficients](../TorsionWeightOneFourier.lean) · [Character projection](../WeightOneCharacterFourier.lean) · [Realization](../TorsionWeightOneRealization.lean) |
| Weight one, level eight, Conrey 3 with the trivial character | Eta-quotient realization with its full Fourier expansion and its constants at the singular cusps. [Weight-one proof](../LevelEightWeightOne.lean) |

`productFactorRealization` bundles a primitive pair in any positive weight, at any admissible level and dilation. Its `.property` identifies the underlying function with the original GP factor. At a cusp represented by $\gamma$, `constantTermAt_productFactorRealization` evaluates its constant as `productFactorCuspValue`. For a dilation $t$, provide a matrix whose first column is $(t\gamma_{00},\gamma_{10})/\gcd(t,\gamma_{10})$. Lean checks both integer entries. Pass two factor realizations to `realizedProductColumn` for either an ordinary product or a split-prime Hecke translate. [All-weight constructor](../TorsionWeightOneRealization.lean) · [All-weight boundary formula](../ProductFactorBoundary.lean) · [Column constructor](../FactorRealization.lean) · [Hecke coefficients and cusp constants](HeckeColumn.lean)
