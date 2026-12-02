module

public import Dimension.Character.FrickeRemainderDegree
public import Dimension.Character.FrickeCuspSum
public import Dimension.Character.FrickeSectionEquiv
import Mathlib.Tactic

/-! # Recovering the dimension from the two elliptic sums

All ordinary remainders vanish, and the parabolic terms sum to the conductor
correction. Each remaining identity is indexed by the actual places over one
elliptic value of j.
-/

@[expose] public noncomputable section
open AlgebraicCurve ModularCurve.LevelN
namespace WeightTwoCusps.CharacterDimension
variable {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "n" => Fintype.card (ZMod N)ˣ
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E

theorem frickeCorrectionIdentity_of_elliptic_sums {k : ℕ} {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k + ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    ((∑ v : {v : Place ℂ L // 0 < v.ord (J - 1728)}, R v.val : ℤ) : ℚ) =
        (12*n : ℚ) * ((gamma0EllipticTwoCount N : ℚ)/4 - gammaFour k * ellipticTwo K.contains) →
    ((∑ v : {v : Place ℂ L // 0 < v.ord J}, R v.val : ℤ) : ℚ) =
        (12*n : ℚ) * ((gamma0EllipticThreeCount N : ℚ)/3 - gammaThree k * ellipticThree K.contains) →
    FrickeCorrectionIdentity E K A hA := by
  intro R h2 h3
  have hd := degree_characterRemainder_eq_three_fibers N E A hA
  have hc := character_sum_cusp_remainders_places N E K A hA
  change R.degree = _ at hd
  unfold FrickeCorrectionIdentity characterRemainderDegree
  change (R.degree : ℚ) + _ = _
  rw [hd, gamma0Fricke_poleCount, Int.cast_add, Int.cast_add, h2, h3]
  change 2 * (((∑ v : {v : Place ℂ L // v.ord J < 0}, R v.val : ℤ) : ℚ) + gamma0CuspCount N) = _ at hc
  linarith only [hc]

end WeightTwoCusps.CharacterDimension
