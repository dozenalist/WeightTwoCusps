module

public import Dimension.Character.FrickePoleDivisor
public import Dimension.Character.FrickePlacesCharacter
public import Dimension.Character.FrickeWeightTwo
import Mathlib.Tactic

/-! # Character cusp forms as sections of an explicit divisor on X₀(N) -/

@[expose] public noncomputable section
open AlgebraicCurve
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
variable {χ : DirichletCharacter ℂ N} {k : ℕ}
local notation "n" => Fintype.card (ZMod N)ˣ
local notation "F₀" => (gamma0FrickeField N E)

theorem frickeCharacterPower_mem_cuspPoleBound (f : cuspFormsWithCharacter k χ) :
    frickeCharacterPower E (cuspToModFormCharSpace k χ.toUnitHom f) ∈
      LSpace (frickeCuspPoleBound E k) := by
  have := gamma0FrickeField_finiteDimensional N E
  by_cases hf : f = 0
  · subst f
    rw [map_zero]
    have hz : frickeCharacterPower E (0 : modFormCharSpace (k : ℤ) χ.toUnitHom) = 0 := by
      apply Subtype.ext
      apply (represents_frickeCharacterPower E _).unique
      refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
      change ((0 : UpperHalfPlane → ℂ) ^ (12*n) / _) * _ = 0
      rw [zero_pow (Nat.mul_pos (by decide : 0 < 12) Fintype.card_pos).ne']
      funext τ
      exact mul_eq_zero_of_left (zero_div _) _
    simp [hz]
  · apply mem_cuspPoleBound_of_cover E (gamma0FrickeJ_transcendental N E).ne_zero (k*n)
    exact frickeCharacterPower_orders E f hf

/-- The section map, its injectivity, and the divisor containing its image
are all constructed from the analytic forms. -/
theorem exists_frickeCuspSections (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    ∃ Φ : cuspFormsWithCharacter k χ →ₗ[ℂ] LSpace (characterSectionDivisor E A hA),
      Function.Injective Φ ∧ ∀ f, (Φ f).val =
        frickeRatioMap E A hA (cuspToModFormCharSpace k χ.toUnitHom f) :=
  exists_cuspSections_divisorFloor E A hA _ _ (ordDivisor_apply _ _) (frickeCharacterPower_mem_cuspPoleBound E)

/-- The sum of remainders of local orders modulo 12φ(N). -/
def characterRemainderDegree (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) : ℤ :=
  (divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA))
    (12*n)).degree

theorem characterRemainderDegree_independent (A B : modFormCharSpace (k : ℤ) χ.toUnitHom)
    (hA : A ≠ 0) (hB : B ≠ 0) : characterRemainderDegree E A hA = characterRemainderDegree E B hB :=
  congrArg Divisor.degree (character_remainder_independent E _ A B hA hB)

/-- For the individual upper bound the only remaining input is a numerical
identity for the local remainders. -/
theorem finrank_le_formula_of_remainder_degree (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hdeg : ((frickeCuspPoleBound (N := N) E k).degree : ℚ) - characterRemainderDegree E A hA =
      (12*n : ℚ) * (eulerTerm k K.contains + gamma0Dimension N - 1)) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) ≤ formula k K.contains := by
  letI : HasCanonicalDivisor (K := ℂ) (F := F₀) := hasCanonicalDivisor_of_isCurveOver
  exact finrank_le_formula_of_fricke_remainders E K hk hp (gamma0FrickeField_genus N E) A hA
    (frickeCharacterPower_mem_cuspPoleBound E) hdeg

end WeightTwoCusps.CharacterDimension
