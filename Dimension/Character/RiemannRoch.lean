module

public import Dimension.Character.DualWeight
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Applying function-field Riemann–Roch to models for the character spaces -/

@[expose] public section
open AlgebraicCurve KaehlerDifferential

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- The index, elliptic and cusp contributions to the Euler characteristic. -/
def eulerTerm (k : ℕ) (contains : ZMod N → Bool) : ℚ :=
  ((k : ℚ) - 1) * indexTerm N / 12 +
    gammaFour k * ellipticTwo contains + gammaThree k * ellipticThree contains -
    cuspTerm contains / 2

theorem formula_eq_euler_add_dual (k : ℕ) (hk : 2 ≤ k) (K : CharacterKernel χ)
    (hp : χ (-1) = (-1 : ℂ) ^ k) :
    formula k K.contains = eulerTerm k K.contains + Module.finrank ℂ (dualWeightSpace k χ) := by
  rw [formula, ite_eq_left ((parityTest_iff K k).mpr hp), eulerTerm, finrank_dualWeightSpace k hk K]
  split_ifs <;> push_cast <;> ring

section Divisors

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F] [IsCurveOver ℂ F]
  [HasCanonicalDivisor (K := ℂ) (F := F)]

/-- Riemann–Roch computes the analytic Euler characteristic once the two section
spaces are identified. The divisor degree and these identifications are geometric inputs. -/
theorem eulerCharacteristic_eq_of_divisor (k : ℕ) {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0) (D : Divisor ℂ F)
    (cuspSections : cuspFormsWithCharacter k χ ≃ₗ[ℂ] LSpace D)
    (dualSections : dualWeightSpace k χ ≃ₗ[ℂ] LSpace (canonicalDivisorOf hω - D)) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℤ) - Module.finrank ℂ (dualWeightSpace k χ) =
      Divisor.degree D + 1 - AlgebraicCurve.genus ℂ F := by
  classical
  have : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have rr :=
    P2MW.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.AlgebraicCurve.RegularDifferentialsFinrank.riemannRoch_and_constantsAreBase
      (K := ℂ) (F := F)
  exact (congrArg₂ (· - ·)
    (congrArg (Nat.cast : ℕ → ℤ) cuspSections.finrank_eq)
    (congrArg (Nat.cast : ℕ → ℤ) dualSections.finrank_eq)).trans (rr.1 hω D)

/-- The analytic comparison and a degree computation suffice for the exact rational
formula, before natural-number rounding. -/
theorem finrank_eq_formula_of_divisor (k : ℕ) (hk : 2 ≤ k) (K : CharacterKernel χ)
    (hp : χ (-1) = (-1 : ℂ) ^ k) {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0) (D : Divisor ℂ F)
    (cuspSections : cuspFormsWithCharacter k χ ≃ₗ[ℂ] LSpace D)
    (dualSections : dualWeightSpace k χ ≃ₗ[ℂ] LSpace (canonicalDivisorOf hω - D))
    (degree_eq : (Divisor.degree D : ℚ) + 1 - AlgebraicCurve.genus ℂ F = eulerTerm k K.contains) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  have hq : (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) - Module.finrank ℂ (dualWeightSpace k χ) =
      (Divisor.degree D : ℚ) + 1 - AlgebraicCurve.genus ℂ F := by
    exact_mod_cast eulerCharacteristic_eq_of_divisor k hω D cuspSections dualSections
  rw [degree_eq] at hq
  rw [formula_eq_euler_add_dual k hk K hp]
  linarith

end Divisors
end WeightTwoCusps.CharacterDimension
