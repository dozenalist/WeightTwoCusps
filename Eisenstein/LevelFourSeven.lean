module

public import Dimension.Character.OddLevelFour
public import Eisenstein.CuspBasis.Tactic
public import Eisenstein.Weights.«7».Levels.«4».Characters.«3».Basis.Forms
public import WeightTwoCusps.Tactic.EtaSimps

/-! # The two PARI product sums of weight seven and character 3 at level four

Each vector pairs the corrected weight-two factors of indices two and four
with the same two weight-five character series. The constants of one series
are supported at denominator divisor one, those of the other at four. On each
support the two correction terms cancel in the GP coordinates.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Weight7.Level4.Char3

open UpperHalfPlane
open Conrey.Level4.Char3 (character kernel)

theorem cuspidal (j : Fin 2) :
    ∃ f : cuspFormsWithCharacter 7 character, (f.val : ℍ → ℂ) = forms j := by
  have hp := Conrey.Level4.Char3.primitive
  have ho := Conrey.Level4.Char3.at_neg_one
  fin_cases j <;> cusp_supported_member

@[eta_simps, eisenstein_cache] theorem form1_first_coeffs : first_coeffs 3 form1 = [0, 2, 4] := by
  cusp_basis_check_prefix

@[eta_simps, eisenstein_cache] theorem form2_first_coeffs :
    first_coeffs 3 form2 = [0, 4, -112] := by
  cusp_basis_check_prefix

theorem dimensionFormula : Module.finrank ℂ (cuspFormsWithCharacter 7 character) =
    CharacterDimension.cuspDim 7 (by decide) kernel := by
  unfold CharacterDimension.cuspDim
  rw [← CharacterDimension.finrank_eq_formula_levelFour_of_odd kernel
    Conrey.Level4.Char3.at_neg_one 7 (by decide), Nat.floor_natCast]
  rfl

end WeightTwoCusps.Eisenstein.Weight7.Level4.Char3
