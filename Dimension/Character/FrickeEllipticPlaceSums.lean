module

public import Dimension.Character.FrickeEllipticRemainderSums
public import Dimension.Character.FrickeRemainderDegree
public import Dimension.Character.FrickeEllipticCorrections
import Mathlib.Tactic

/-! # Character remainders above the elliptic points of the j-line -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound (rho)

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
  {k : ℕ} {χ : DirichletCharacter ℂ N}

local notation "n" => Fintype.card (ZMod N)ˣ
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E

private theorem fiber_sum_congr {F : Type*} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    {a b : F} (hab : a = b) (D : Divisor ℂ F) :
    (∑ v : {v : Place ℂ F // 0 < v.ord a}, D v.val) =
    (∑ v : {v : Place ℂ F // 0 < v.ord b}, D v.val) := by
  subst b
  rfl


/-- Sum of the character remainders at the places of X₀(N) over 1728. -/
theorem fricke_ellipticTwo_places_sum (hN : 2 ≤ N) (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k +
      ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    ((∑ v : {v : Place ℂ L // 0 < v.ord (J - 1728)}, R v.val : ℤ) : ℚ) =
      (12*n : ℚ) * ((gamma0EllipticTwoCount N : ℚ)/4 - gammaFour k * ellipticTwo K.contains) := by
  intro R
  have h := fricke_S_remainder_sum N E hN A hA
  change (∑ v : {v : Place ℂ L // 0 < v.ord (J - algebraMap ℂ L 1728)}, R v.val) = _ at h
  rw [fiber_sum_congr (show J - algebraMap ℂ L 1728 = J - 1728 by rw [map_ofNat]) R] at h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h, show (12*(n:ℤ))/2 = 6*n by omega, ← fricke_S_root_sum K hp A hA]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast]
  ring

/-- Sum of the character remainders at the places of X₀(N) over zero. -/
theorem fricke_ellipticThree_places_sum (hN : 2 ≤ N) (K : CharacterKernel χ) (hp : χ (-1) = (-1 : ℂ)^k)
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    let R := divisorRemainder (frickeCuspPoleBound E k +
      ordDivisor _ (frickeCharacterPower_ne_zero E A hA)) (12*n)
    ((∑ v : {v : Place ℂ L // 0 < v.ord J}, R v.val : ℤ) : ℚ) =
      (12*n : ℚ) * ((gamma0EllipticThreeCount N : ℚ)/3 - gammaThree k * ellipticThree K.contains) := by
  intro R
  have h := fricke_ST_remainder_sum N E hN A hA
  change (∑ v : {v : Place ℂ L // 0 < v.ord J}, R v.val) = _ at h
  simp only [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [h, show (12*(n:ℤ))/3 = 4*n by omega, ← fricke_ST_root_sum K hp A hA]
  simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sum, Int.cast_natCast]
  ring

end WeightTwoCusps.CharacterDimension

