module

public import Eisenstein.CuspBasis.Search.ToricWeightThree
public import Eisenstein.CuspBasis.Search.ToricHeckeSymbols
import all Eisenstein.CuspBasis.Search.ToricHeckeSymbols
import Mathlib.NumberTheory.ModularForms.LFunction

/-! # The first toric period and the completed critical value -/

public noncomputable section

open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint UpperHalfPlane
open TauCeti TauCeti.ModularSymbols MeasureTheory
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Both summands of the plus period have the same edge at `(0,1)`. Its polynomial
is `Y^w`, so the integral from zero to infinity is the Mellin integral at one,
multiplied by `i` from the parametrization of the imaginary axis. -/
theorem toricManinPeriod_zero_one {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = (w : ℤ) + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) :
    toricManinPeriod hk f 0 1 = Complex.I * ModularForm.Λ (by omega : 0 < k) f 1 := by
  have integrand : periodIntegrand f (linearFormPow ℂ w 1 0) = (f : ℍ → ℂ) := by
    funext z
    simp
  have edge := cuspIntegral_smul_zero_smul_infty (f : ℍ → ℂ)
    (g := (1 : GL (Fin 2) ℚ)) (by simp)
  simp only [one_smul] at edge
  simp only [toricManinPeriod, toricManinSymbol, neg_zero, Int.cast_zero, Int.cast_one]
  rw [maninEdge_of_lift (1 : SL(2, ℤ)) (by funext i; fin_cases i <;> simp)]
  simp only [map_one, one_smul, Module.End.one_apply, periodMap_symbol, integrand, edge,
    GeneralLinearGroup.geodesicIntegral_def, SlashAction.slash_one]
  rw [← two_mul, mul_div_cancel_left₀ _ two_ne_zero, CuspForm.Λ_eq_mellin, mellin]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  simp [ht', ofComplex_apply_of_im_pos]

/-- The scalar multiplying a normalized newform in the toric expansion is nonzero
in all weights at least three. -/
theorem toricManinPeriod_ne_zero {N w : ℕ} [NeZero N] {k : ℤ} (hk : k = (w : ℤ) + 2)
    (hk3 : 3 ≤ k) (g : HeckeRing.GL2.Newform N k) :
    toricManinPeriod hk g.toCuspForm 0 1 ≠ 0 := by
  rw [toricManinPeriod_zero_one]
  exact mul_ne_zero Complex.I_ne_zero
    (left_ne_zero_of_mul (newform_L_one_ne_zero_of_three_le hk3 g))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
