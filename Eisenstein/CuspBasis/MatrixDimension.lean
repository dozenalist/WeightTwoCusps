module

public import Dimension.Character.General
public import Eisenstein.CuspBasis.Matrix

/-! # Arithmetic dimension bounds for GP matrix certificates -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open Module UpperHalfPlane

namespace WeightTwoCusps.Eisenstein

variable {N p d w : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {ι : Type*}
    (P : Fin p → modFormCharSpace (w : ℤ) χ.toUnitHom) (C : Matrix (Fin p) (Fin d) ℂ)
    (K : CharacterKernel χ) (R : ι → SL(2, ℤ)) (hR : CoversSingularCusps K R)
    (hw : 2 ≤ w) (rows : Fin d → ℕ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hB : productBoundaryMatrix R P * C = 0)
    (hD : D * (productFourierMatrix rows P * C) = 1)
    (hbound : CharacterDimension.cuspDim w hw K ≤ d)

/-- In weight at least two the executable character dimension supplies the final bound. -/
def productMatrixBasisOfCuspDim : Basis (Fin d) ℂ (cuspFormsWithCharacter w χ) :=
  productMatrixBasis P C K R hR rows D hB hD
    ((CharacterDimension.finrank_eq_cuspDim K w hw).le.trans hbound)

@[simp] theorem productMatrixBasisOfCuspDim_apply (j : Fin d) :
    ((productMatrixBasisOfCuspDim P C K R hR hw rows D hB hD hbound j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, ((P i).val : ℍ → ℂ))) :=
  productMatrixBasis_apply ..

end WeightTwoCusps.Eisenstein
