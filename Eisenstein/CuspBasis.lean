module

public import Eisenstein.CuspBasis.Simps
public import Eisenstein.CuspBasis.ReconstructAuto
public import Eisenstein.CuspBasis.Properties
public import Eisenstein.CuspBasis.Print
public import Eisenstein.CuspBasis.MatrixDimension
public import Eisenstein.LevelEightWeightOne

namespace MatrixGroups
open scoped MatrixGroups

-- In a cusp-form declaration the full modular group denotes its image in GL₂(ℝ).
scoped macro_rules
  | `(CuspForm (SL(2, ℤ)) $k) => `(CuspForm 𝒮ℒ $k)
  | `(CuspForm (SL(2, Z)) $k) => `(CuspForm 𝒮ℒ $k)

end MatrixGroups
