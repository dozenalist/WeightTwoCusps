module

import Eisenstein.CuspBasis

/-! The live search at (8,3,3) recovers the certified catalogue expression. -/

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane

namespace WeightTwoCusps.Eisenstein.CuspBasis.Tests
noncomputable section

#time @[cusp_basis_simps] def weightThree :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 3 Conrey.Level8.Char3.character) := by
  cusp_basis +upper_triangular

end
end WeightTwoCusps.Eisenstein.CuspBasis.Tests
