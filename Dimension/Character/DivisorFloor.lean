module

public import Dimension.Character.HigherDivisor
import Mathlib.Tactic

/-! # Dividing a pole bound by the order of a character

If the character is killed by an m-th power, its integral divisor is recovered
from the bound on that power by taking the floor at every place. The discarded
remainders record the local corrections to the degree.
-/
@[expose] public noncomputable section

open AlgebraicCurve
namespace WeightTwoCusps.CharacterDimension
variable {F : Type*} [Field F] [Algebra ℂ F]

def divisorFloor (C : Divisor ℂ F) (m : ℕ) : Divisor ℂ F :=
  C.mapRange (fun n ↦ n / (m : ℤ)) (Int.zero_ediv _)

def divisorRemainder (C : Divisor ℂ F) (m : ℕ) : Divisor ℂ F :=
  C.mapRange (fun n ↦ n % (m : ℤ)) (Int.zero_emod _)

theorem divisorFloor_decomposition (C : Divisor ℂ F) (m : ℕ) :
    divisorRemainder C m + m • divisorFloor C m = C := by
  ext v
  change C v % (m : ℤ) + m • (C v / (m : ℤ)) = C v
  rw [nsmul_eq_mul, mul_comm]
  exact Int.emod_add_ediv_mul _ _

theorem degree_divisorFloor (C : Divisor ℂ F) (m : ℕ) :
    (m : ℤ) * (divisorFloor C m).degree = C.degree - (divisorRemainder C m).degree := by
  have h := congrArg Divisor.degree (divisorFloor_decomposition C m)
  rw [map_add, map_nsmul, nsmul_eq_mul] at h
  omega

/-- The exact integral bound for a quotient x follows from the pole bound
for xᵐ B, with B any nonzero rational function. -/
theorem mem_divisorFloor_iff {m : ℕ} (hm : 0 < m) (C P : Divisor ℂ F)
    {B : F} (hB : B ≠ 0) (hP : ∀ v, P v = v.ord B) (x : F) :
    x ∈ LSpace (divisorFloor (C + P) m) ↔ x^m * B ∈ LSpace C := by
  by_cases hx : x = 0
  · simp [hx, zero_pow hm.ne']
  have hpow : x^m * B ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) hB
  simp only [LSpace, mem_riemannRochSpace_iff, hx, hpow, false_or]
  apply forall_congr'
  intro v
  have hv := v.ord_zpow x (m : ℤ)
  rw [zpow_natCast] at hv
  rw [v.ord_mul (pow_ne_zero _ hx) hB, hv]
  change -((C v + P v) / (m : ℤ)) ≤ v.ord x ↔ _
  rw [hP, neg_le, Int.le_ediv_iff_mul_le (by exact_mod_cast hm : (0 : ℤ) < m)]
  constructor <;> intro h <;> linarith only [h]

end WeightTwoCusps.CharacterDimension
