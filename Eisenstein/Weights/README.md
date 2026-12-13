# Explicit examples of Eisenstein product bases

[The examples module](../Weights.lean) imports four positive-dimensional bases
with independent proofs. The general [basis tactic](../CuspBasis/README.md)
works without importing these examples or generating files for each space.

| Weight | Level | Conrey label | Dimension | Proof |
| ---: | ---: | ---: | ---: | --- |
| 3 | 8 | 3 | 1 | [Weight-one factor](3/Levels/8/Characters/3/Basis/Basis.lean) |
| 7 | 4 | 3 | 2 | [Boundary and coefficient matrices](../CuspBasis/LevelFourCertificate.lean) |
| 8 | 2 | 1 | 1 | [Eta product](8/Levels/2/Characters/1/Basis/Basis.lean) |
| 12 | 1 | 1 | 1 | [Discriminant](12/Levels/1/Characters/1/Basis/Basis.lean) |

The remaining character spaces formerly listed here can be requested by level,
weight and label with [the Lean search](../scripts/product_basis.lean).
A search result need not have the ordering of the old PARI catalogue.
