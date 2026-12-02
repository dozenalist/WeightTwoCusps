module

public import Eisenstein.TorsionWeightOneRealization
public import Eisenstein.Weights.«3».Levels.«8».Characters.«3».Basis.Basis

/-! # The level-eight GP basis from the general primitive weight-one factor -/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Weight3.Level8.Char3

open UpperHalfPlane
open Conrey.Level8.Char3 (character)

#time
/-- The common factor of the three GP products, with the prescribed character. -/
def primitiveFactor : CharacterRealization 1 character weightOneFactor := by
  simpa only [show ((1 : ℕ+) : ℕ) = 1 from rfl, Nat.cast_one, weightOneFactor,
    raisedFactorCharacter, Conrey.Level1.Char1.character,
    DirichletCharacter.changeLevel_one, DirichletCharacter.changeLevel_self, mul_one] using
    productFactorRealization (N := 8) character Conrey.Level1.Char1.character 1 1 (by decide)
      (by rw [Conrey.Level8.Char3.at_neg_one, Conrey.Level1.Char1.at_neg_one]; norm_num)
      Conrey.Level8.Char3.primitive Conrey.Level1.Char1.primitive

def primitiveFactorBasis : Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 3 character) :=
  basisOfWeightOne primitiveFactor.val primitiveFactor.property

@[simp] theorem primitiveFactorBasis_apply (j : Fin 1) :
    ((primitiveFactorBasis j).val : ℍ → ℂ) = forms j :=
  basisOfWeightOne_apply _ _ j

theorem primitiveFactorBasis_eq_basis : primitiveFactorBasis = basis :=
  DFunLike.ext _ _ fun j ↦ Subtype.ext <| DFunLike.coe_injective <|
    (primitiveFactorBasis_apply j).trans (basis_apply j).symm

end WeightTwoCusps.Eisenstein.Weight3.Level8.Char3
