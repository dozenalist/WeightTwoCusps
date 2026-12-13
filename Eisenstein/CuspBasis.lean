module

public import Eisenstein.CuspBasis.Simps
public import Eisenstein.CuspBasis.ReconstructAuto
public import Eisenstein.CuspBasis.Properties
public import Eisenstein.CuspBasis.Print
public import Eisenstein.CuspBasis.MatrixDimension
public import Eisenstein.CuspBasis.Search.SturmSpan
public import Eisenstein.CuspBasis.Search.BorisovGunnells
public import Eisenstein.CuspBasis.Search.SpanningBasis
public import Eisenstein.CuspBasis.Search.Complete
public import Eisenstein.CuspBasis.Search.PrimitiveTest
public import Eisenstein.CuspBasis.LevelSevenCertification
public import Eisenstein.CuspBasis.Search.FieldFaithful
public import Eisenstein.LevelEightWeightOne

/-!
# Cusp bases and their Fourier coefficients

Use `cusp_basis` to construct an ordered basis and `@[cusp_basis_simps]` to
obtain the expansion of each vector through degree 99. The general success
theorem is `WeightTwoCusps.Eisenstein.CuspBasis.Search.basis_eq_ok`.
-/

namespace MatrixGroups
open scoped MatrixGroups

-- In a cusp-form declaration the full modular group denotes its image in GL₂(ℝ).
scoped macro_rules
  | `(CuspForm (SL(2, ℤ)) $k) => `(CuspForm 𝒮ℒ $k)
  | `(CuspForm (SL(2, Z)) $k) => `(CuspForm 𝒮ℒ $k)

end MatrixGroups
