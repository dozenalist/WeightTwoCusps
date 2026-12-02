module

public import Dimension.Character.FrickeCorrections
public import Dimension.Character.FrickeHolomorphicFractions
public import Dimension.Character.FrickeInverseOrders
public import Dimension.Character.FrickeInverseQuotient
import Mathlib.Tactic

/-! # Analytic cusp forms and the Riemann–Roch space on X₀(N)

A rational section is represented by a quotient P/Q of holomorphic modular
forms. Its local divisor inequalities make A·P/Q holomorphic and cuspidal in
every chart. This gives the inverse to division by A.
-/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
variable {k : ℕ} {χ : DirichletCharacter ℂ N}
local notation "L" => gamma0FrickeField N E

def frickeCuspSectionsEquiv (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    cuspFormsWithCharacter k χ ≃ₗ[ℂ] LSpace (characterSectionDivisor E A hA) := by
  let Φ := (exists_frickeCuspSections E A hA).choose
  obtain ⟨hinj, hΦ⟩ := (exists_frickeCuspSections E A hA).choose_spec
  apply LinearEquiv.ofBijective Φ ⟨hinj, ?_⟩
  intro x
  by_cases hx : x.val = 0
  · exact ⟨0,(map_zero Φ).trans (Subtype.ext hx.symm)⟩
  obtain ⟨w,P,Q,hQ,h⟩ := exists_frickeRatioMap_trivial E x.val
  have hP : gamma0TrivialCharForm P ≠ 0 := by
    intro hz
    rw [hz, map_zero] at h
    exact hx h.symm
  have hQ' : Q ≠ 0 := by
    rintro rfl
    exact hQ (Subtype.ext (ModularForm.ext fun _ ↦ rfl))
  have ho := fricke_inverse_local_orders E A hA (gamma0TrivialCharForm P) (gamma0TrivialCharForm Q)
    hP hQ (h.symm ▸ x.property)
  obtain ⟨f,hf⟩ := exists_cuspFormWithCharacter_of_quotient_orders A P Q hQ' ho.1 ho.2
  refine ⟨f, Subtype.ext ?_⟩
  change ((exists_frickeCuspSections E A hA).choose f).val = x.val
  rw [hΦ, ← h]
  apply frickeRatioMap_eq_of_cross_mul E A _ hA P Q hQ
  simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using hf

theorem finrank_cuspFormsWithCharacter_eq_ell (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = ell (characterSectionDivisor E A hA) :=
  (frickeCuspSectionsEquiv E A hA).finrank_eq

/-- Computing the local remainders for this one character proves its
dimension formula directly, in every compatible weight at least three. -/
theorem finrank_eq_formula_of_fricke_corrections (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ)^k) (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hlocal : FrickeCorrectionIdentity E K A hA) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  have : HasCanonicalDivisor (K := ℂ) (F := L) := hasCanonicalDivisor_of_isCurveOver
  apply finrank_eq_formula_of_higher_divisor K k hk hp (gamma0FrickeField_genus N E)
    (gamma0Fricke_dJ_ne_zero N E) _ (frickeCuspSectionsEquiv E A hA)
  rw [gamma0FrickeField_genus N E]
  exact characterSectionDivisor_degree_of_fricke_corrections E K A hA hlocal

end WeightTwoCusps.CharacterDimension
