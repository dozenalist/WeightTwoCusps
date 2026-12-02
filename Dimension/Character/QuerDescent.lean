module

public import Dimension.Character.WeightTwoFormula
import Mathlib.Tactic

/-! # Character descent of the higher even-weight dimension formula

Quer proves the nebentypus formula by inverting the ordinary dimension formulas
for intermediate levels (Acta Arith. 145 (2010), Theorems 4.1–4.2). In even
weight the intermediate levels above a compatible character kernel contain
the center. Their elliptic and parabolic terms can all be written as cyclic
orbit counts. The calculation below carries out the inversion simultaneously
for the index and all three orbits.
-/

@[expose] public noncomputable section

open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

def twelveGammaFour (k : ℕ) : ℤ :=
  if k % 4 = 0 then 3 else if k % 4 = 2 then -3 else 0

def sixGammaThree (k : ℕ) : ℤ :=
  if k % 3 = 0 then 2 else if k % 3 = 2 then -2 else 0

/-- Twelve times the higher-weight Riemann–Roch expression in orbit coordinates.
For an intermediate group containing the center, `2*s-i` is the number of
fixed cosets of `S` and `(3*r-i)/2` is the number of fixed cosets of `ST`. -/
def evenCycleEuler (k : ℕ) (i s r t : ℤ) : ℤ :=
  (k - 1 : ℤ) * i + twelveGammaFour k * (2 * s - i) + sixGammaThree k * (3 * r - i) - 6 * t

variable {N : ℕ} [NeZero N]

/-- The even-weight orbit contribution attached to a character kernel. -/
def characterEuler (k : ℕ) (J : Subgroup (ZMod N)ˣ) : ℤ :=
  evenCycleEuler k (Gamma0 N).index (singularCycleCount S J)
    (singularCycleCount (S * T) J) (singularCycleCount T J)

/-- The sum of the character contributions is the ordinary intermediate-level
Euler term. This counting identity is independent of analytic dimension theorems. -/
theorem fixedSum_characterEuler (k : ℕ) (H : Subgroup (ZMod N)ˣ) :
    fixedSum (fun β ↦ characterEuler k β.ker) H =
      evenCycleEuler k (gammaH H).index (Nat.card (cycles (gammaH H) S))
        (Nat.card (cycles (gammaH H) (S * T))) (Nat.card (cycles (gammaH H) T)) := by
  classical
  rw [index_gammaH, ← card_chars_trivialOn H, card_cycles_gammaH, card_cycles_gammaH,
    card_cycles_gammaH]
  simp only [fixedSum, characterEuler, evenCycleEuler, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul]

/-- Descent from the ordinary Riemann–Roch formula to a single even character.
The two analytic inputs are the character-free dimensions on the intermediate
groups above its kernel and equality of dimensions for its Galois conjugates. -/
theorem finrank_eq_formula_of_even_intermediate {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) {k : ℕ} (hk : 3 ≤ k) (he : Even k) (hp : χ (-1) = 1)
    (hconj : ∀ β : (ZMod N)ˣ →* ℂˣ, β.ker = χ.toUnitHom.ker →
      Module.finrank ℂ (cuspFormCharSpace k β) = Module.finrank ℂ (cuspFormsWithCharacter k χ))
    (hrr : ∀ H : Subgroup (ZMod N)ˣ, χ.toUnitHom.ker ≤ H →
      12 * (Module.finrank ℂ (CuspForm (gammaH H) k) : ℤ) =
        evenCycleEuler k (gammaH H).index (Nat.card (cycles (gammaH H) S))
          (Nat.card (cycles (gammaH H) (S * T))) (Nat.card (cycles (gammaH H) T))) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  classical
  let w (β : (ZMod N)ˣ →* ℂˣ) :=
    12 * (Module.finrank ℂ (cuspFormCharSpace k β) : ℤ) - characterEuler k β.ker
  have hw : w χ.toUnitHom = 0 := by
    apply eq_zero_of_fixedSum_eq_zero w χ.toUnitHom
    · intro β h
      simp only [w, h, hconj β h, cuspFormsWithCharacter]
    intro H hH
    have h := hrr H hH
    rw [← fixedSum_characterEuler, finrank_gammaH_eq_sum, Nat.cast_sum] at h
    simpa only [w, fixedSum, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_eq_zero] using h
  change 12 * (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℤ) - _ = 0 at hw
  have h := congrArg (Int.cast : ℤ → ℚ) (sub_eq_zero.mp hw)
  simp only [characterEuler, evenCycleEuler, singularCycleCount_T K] at h
  push_cast at h
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  rw [hi, two_mul_singularCycleCount K hp, three_mul_singularCycleCount K hp] at h
  have h4 : (twelveGammaFour k : ℚ) = 12 * gammaFour k := by
    unfold twelveGammaFour gammaFour
    split_ifs <;> norm_num
  have h3 : (sixGammaThree k : ℚ) = 6 * gammaThree k := by
    unfold sixGammaThree gammaThree
    split_ifs <;> norm_num
  rw [h4, h3] at h
  rw [formula, ite_eq_left ((parityTest_iff K k).mpr (hp.trans he.neg_one_pow.symm))]
  simp only [show k ≠ 2 by omega, false_and, ite_false, zero_add]
  linear_combination h / 12

end WeightTwoCusps.CharacterDimension
