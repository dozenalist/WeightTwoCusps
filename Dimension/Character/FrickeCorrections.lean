module

public import Dimension.Character.FrickeSections
public import Dimension.Character.FrickePoleDegree
import Mathlib.Tactic

/-! # The arithmetic identity for the character corrections to Riemann–Roch -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
  [Algebra (ModularCurve.LevelN.ring N) E] [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E]
  [IsFractionRing (ModularCurve.LevelN.ring N) E]
variable {χ : DirichletCharacter ℂ N} {k : ℕ}
local notation "n" => Fintype.card (ZMod N)ˣ

/-- The contributions at elliptic values and cusps after clearing by 12φ(N).
One is added back for each pole because the cusp condition is strict. -/
def FrickeCorrectionIdentity (K : CharacterKernel χ)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) : Prop :=
  (characterRemainderDegree E A hA : ℚ) +
    Nat.card {v : Place ℂ (gamma0FrickeField N E) // v.ord (gamma0FrickeJ N E) < 0} =
    (12*n : ℚ) * ((gamma0EllipticTwoCount N : ℚ)/4 - gammaFour k * ellipticTwo K.contains +
      (gamma0EllipticThreeCount N : ℚ)/3 - gammaThree k * ellipticThree K.contains +
      ((gamma0CuspCount N : ℚ) + cuspTerm K.contains)/2)

theorem degree_sub_remainder_of_fricke_corrections (K : CharacterKernel χ)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hlocal : FrickeCorrectionIdentity E K A hA) :
    ((frickeCuspPoleBound (N := N) E k).degree : ℚ) - characterRemainderDegree E A hA =
      (12*n : ℚ) * (eulerTerm k K.contains + gamma0Dimension N - 1) := by
  rw [frickeCuspPoleBound_degree]
  push_cast
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  rw [hi, eulerTerm, gamma0Dimension]
  unfold FrickeCorrectionIdentity at hlocal
  change _ = _ * (_ + (1 + indexTerm N / 12 - _ - _ - _) - 1)
  linarith only [hlocal]

theorem finrank_le_formula_of_fricke_corrections (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ)^k) (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hlocal : FrickeCorrectionIdentity E K A hA) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) ≤ formula k K.contains :=
  finrank_le_formula_of_remainder_degree E K hk hp A hA
    (degree_sub_remainder_of_fricke_corrections E K A hA hlocal)

theorem characterSectionDivisor_degree_of_fricke_corrections (K : CharacterKernel χ)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0)
    (hlocal : FrickeCorrectionIdentity E K A hA) :
    ((characterSectionDivisor E A hA).degree : ℚ) + 1 - gamma0Dimension N = eulerTerm k K.contains := by
  have h := degree_divisorFloor (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
  rw [map_add, ordDivisor_degree, add_zero] at h
  have hh := congrArg (Int.cast : ℤ → ℚ) h
  push_cast at hh
  change (12*n : ℚ) * (characterSectionDivisor E A hA).degree = _ - (characterRemainderDegree E A hA : ℚ) at hh
  rw [degree_sub_remainder_of_fricke_corrections E K A hA hlocal] at hh
  have hn : (12*n : ℚ) ≠ 0 := by positivity
  linarith only [mul_left_cancel₀ hn hh]

end WeightTwoCusps.CharacterDimension
