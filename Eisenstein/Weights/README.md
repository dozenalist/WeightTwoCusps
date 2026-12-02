# Eisenstein product bases

The catalogue covers weights 3 through 12 and every complex Dirichlet character at levels 1 through 20. A directory such as `3/Levels/7/Characters/6` uses the Conrey label 6 modulo 7. The principal character has label 1, including at level 1.

Each `Product<i>.lean` defines the corresponding column of `ep_basis` as a function on the upper half-plane. Indices start at one and match GP. A gap means the search retained that independent column but every basis coordinate on it was zero. `Basis/Forms.lean` gives PARI's cusp basis vectors as linear combinations of the products, in the original order. A zero-dimensional space has an empty family. The character tables, product factors and cyclotomic scalars all use the embedding specified in the GP script. All 7,237 product columns used in this range are ordinary products.

## Using a character space

```lean
import Eisenstein.Weights.«12».Levels.«1».Characters.«1».Basis.Basis

open WeightTwoCusps.Eisenstein.Weight12.Level1.Char1

#check basis
#check basis_apply
#check bundled_form
```

Import `Eisenstein.Weights.«3»` for one weight, or `Eisenstein.Weights` for the full catalogue. The ordinary `Eisenstein` import exposes the reusable tactics. Individual character imports avoid loading thousands of other product declarations.

## Reading a certificate

`Basis/Basis.lean` evaluates the Cohen–Oesterlé arithmetic dimension using the actual character kernel. The catalogue contains 5,507 basis expressions in 621 positive-dimensional spaces. Lean proves an unconditional `Module.Basis` for the following spaces.

| Space | Proof |
| --- | --- |
| All 659 zero-dimensional spaces | Parity, the level-one dimension formula, or valence using cusp orders and elliptic stabilizers |
| Weight 12, level 1, principal character | The two-product combination is a weight-twelve cusp form with first Fourier coefficient one. [Basis](12/Levels/1/Characters/1/Basis/Basis.lean) |
| Weight 8, level 2, principal character | Its three-product combination agrees with the eta quotient η(z)⁸η(2z)⁸ through the Sturm bound. The cusp orders give the matching dimension upper bound. [Basis](8/Levels/2/Characters/1/Basis/Basis.lean) |
| Weight 7, level 4, Conrey 3 | Four product columns give two vectors. Their constants cancel at both singular cusps. [Matrix certificate](../CuspBasis/LevelFourCertificate.lean) |
| Weight 3, level 8, Conrey 3 | An eta quotient realizes the common weight-one factor, and the corrected weight-two combination gives the necessary cusp zeros. [Basis](3/Levels/8/Characters/3/Basis/Basis.lean) |

At weight 3, level 7, Conrey 6, Lean proves that the product sum has constant coefficient zero and first coefficient one. The valence bound gives dimension at most one. In this case `basisOfMembership` requires only the identification of the sum as a cusp form of the indicated character. [Product expression](3/Levels/7/Characters/6/Basis/Forms.lean) · [Basis constructor](3/Levels/7/Characters/6/Basis/Basis.lean)

In a positive-dimensional case with remaining proof obligations, `basisOfCertificates` records the exact analytic inputs. The membership hypothesis identifies every displayed function with a cusp form of the requested character, including vanishing at every cusp. The coefficient hypothesis pairs the Fourier coefficients of those same functions with the rows of the exported inverse minor. Its right-hand side is the identity matrix. Where the cusp-order bound is sharp, this coefficient identity supplies the matching lower bound. The dimension hypothesis in other cases identifies analytic finrank with the executable character formula. `basisOfCertificates_apply` recovers the displayed function at every basis index.

The generated declarations for the remaining 617 positive-dimensional spaces take the following proof inputs. The general character dimension theorem supplies the analytic dimension formula. [Basis certification plan](BASIS_CERTIFICATION.md) · [Dimension theorem](../../Dimension/Character/General.lean)

| Spaces | Inputs still needed for an unconditional basis |
| ---: | --- |
| 1 | Cuspidal membership of the weight-3, level-7, character-6 vector |
| 139 | Cuspidal membership and the displayed dual coefficient identities |
| 477 | Cuspidal membership, the dual coefficient identities and the analytic dimension formula |

The declarations `product<i>_modular` and `form<j>_modular` give bundled modular realizations on Γ₁(N) for 5,643 products and 2,210 basis expressions. The finite character tables certify primitivity, parity and character values. Large coordinates use the notation `cyclotomic% m "a₀ a₁ … / b"`, where the decimal integers denote the exact scalar (a₀ + a₁ζₘ + …)/b. The Lean elaborator checks these integers and the positive denominator.

PARI checks its product expressions against `mfcoefs(mfinit([N,k,χ],1),…)` through the Sturm bound and three additional Fourier coefficients, then computes the inverse of a full-rank minor in a cyclotomic field. Lean can check the matrix arithmetic separately. Applying it to a new space requires bundled factors of the specified character and proofs matching their analytic Fourier and boundary rows with the supplied entries. [Matrix certification and factor coverage](../CuspBasis/GP_CERTIFICATION_ROADMAP.md)

## Regeneration

To inspect one matrix certificate without regenerating the catalogue, run

```sh
EP_EXPORT_CASE=4,7,3 gp -fq -s 256M Eisenstein/scripts/export_product_bases.gp
```

The output is one JSON record. `product_coeffs` gives the Fourier matrix with rows in `pivot_rows` order. `cusp_constants` gives the boundary matrix with rows in `cusp_representatives` order. Each representative lists the four entries of its determinant-one matrix in row order. Both matrices retain all product columns in GP order, including unused ones. The nonzero coordinates in each basis vector use one-based indices into this same list.

The boundary rows use the positive root of order `boundary_field_order` (`M`). The other scalar arrays use the positive root of order `field_order` (`m`), which maps to the `M/m` power of the boundary root. PARI rationalizes the slash constants of its Eisenstein basis using `mfslashexpansion`. The exporter propagates these proposed values with exact Sturm coordinates, checks `B*C = 0`, and checks the left inverse of `A*C`. Lean certification additionally requires proofs identifying these entries with the analytic products. The split-prime Hecke formulas give the Fourier and cusp-constant rules for translated products. [Hecke columns](../CuspBasis/HeckeColumn.lean)

From the repository root, with PARI/GP, Python 3.9+ and the `tmp` directory available, run

```sh
gp -fq -s 256M Eisenstein/scripts/export_product_bases.gp
python Eisenstein/scripts/generate_weights.py
lake build 'Eisenstein.Weights.«12».Levels.«1».Characters.«1».Basis.Basis'
```

`lake build Eisenstein.Weights` checks the entire import tree. The GP export, including the matrix inverses and intermediate unused search columns, is written under `tmp`. The generated Lean modules contain the exact product coordinates and the proof inputs needed to use each space without running GP.
