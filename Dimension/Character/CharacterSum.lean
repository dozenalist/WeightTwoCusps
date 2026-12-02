module

public import Dimension.Character.OddDescent
import Mathlib.Tactic

/-! # Sums of the Cohen–Oesterlé expression

Summing the arithmetic formula over the characters trivial on an intermediate
subgroup gives a signed orbit count. This uses character orthogonality through
the fixed-sum orbit identities and requires no dimension assumption.
-/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

open Classical in
private def signedCharacterEuler (k : ℕ) (α : (ZMod N)ˣ →* ℂˣ) : ℤ :=
  if Even k then (if -1 ∈ α.ker then characterEuler k α.ker else 0)
  else oddCharacterEuler k α.ker - (if -1 ∈ α.ker then oddCharacterEuler k α.ker else 0)

/-- The total orbit contribution on an intermediate group, with the parity of
the weight selecting the central character. -/
def signedIntermediateEuler (k : ℕ) (H : Subgroup (ZMod N)ˣ) : ℤ :=
  if Even k then
    let Γ := gammaH (addMinusOne H)
    evenCycleEuler k Γ.index (Nat.card (cycles Γ S)) (Nat.card (cycles Γ (S * T)))
      (Nat.card (cycles Γ T))
  else oddIntermediateEuler k H - oddIntermediateEuler k (addMinusOne H)

private theorem fixedSum_signedCharacterEuler (k : ℕ) (H : Subgroup (ZMod N)ˣ) :
    fixedSum (signedCharacterEuler k) H = signedIntermediateEuler k H := by
  classical
  by_cases he : Even k
  · have hp : signedCharacterEuler (N := N) k =
        fun α ↦ if -1 ∈ α.ker then characterEuler k α.ker else 0 := by
      funext α
      simp only [signedCharacterEuler, ite_eq_left he]
    rw [hp, signedIntermediateEuler, ite_eq_left he]
    exact (fixedSum_even_part (fun β ↦ characterEuler k β.ker) H).trans
      (fixedSum_characterEuler k (addMinusOne H))
  · have hp : signedCharacterEuler (N := N) k = fun α ↦ oddCharacterEuler k α.ker -
        (if -1 ∈ α.ker then oddCharacterEuler k α.ker else 0) := by
      funext α
      simp only [signedCharacterEuler, ite_eq_right he]
    rw [hp, signedIntermediateEuler, ite_eq_right he,
      ← fixedSum_oddCharacterEuler k H, ← fixedSum_oddCharacterEuler k (addMinusOne H),
      ← fixedSum_even_part (fun β ↦ oddCharacterEuler k β.ker) H]
    simp only [fixedSum, Finset.sum_sub_distrib]

private theorem twelve_formula_eq_signedEuler {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    {k : ℕ} (hk : 3 ≤ k) :
    12 * formula k K.contains = (signedCharacterEuler k χ.toUnitHom : ℚ) := by
  classical
  have hi : ((Gamma0 N).index : ℚ) = indexTerm N := CongruenceIndex.Gamma0_index' N
  have h4 : (twelveGammaFour k : ℚ) = 12 * gammaFour k := by
    unfold twelveGammaFour gammaFour
    split_ifs <;> norm_num
  have h3 : (sixGammaThree k : ℚ) = 6 * gammaThree k := by
    unfold sixGammaThree gammaThree
    split_ifs <;> norm_num
  have hc : (-1 : (ZMod N)ˣ) ∈ χ.toUnitHom.ker ↔ χ (-1) = 1 :=
    ⟨fun h ↦ congrArg Units.val (MonoidHom.mem_ker.mp h), fun h ↦ Units.ext h⟩
  have hsign : χ (-1) = 1 ∨ χ (-1) = -1 := sq_eq_one_iff.mp (by
    rw [← map_pow, neg_one_sq, map_one])
  by_cases he : Even k
  · rw [signedCharacterEuler, ite_eq_left he]
    by_cases hχ : χ (-1) = 1
    · rw [ite_eq_left (hc.mpr hχ), formula,
        ite_eq_left ((parityTest_iff K k).mpr (hχ.trans he.neg_one_pow.symm))]
      simp only [characterEuler, evenCycleEuler, singularCycleCount_T K, show k ≠ 2 by omega,
        false_and, ite_false, zero_add]
      push_cast
      rw [hi, two_mul_singularCycleCount K hχ, three_mul_singularCycleCount K hχ, h4, h3]
      ring
    · rw [ite_eq_right (hc.not.mpr hχ), formula,
        ite_eq_right ((parityTest_iff K k).not.mpr (fun h ↦ hχ (h.trans he.neg_one_pow)))]
      norm_num
  · have ho := Nat.not_even_iff_odd.mp he
    rw [signedCharacterEuler, ite_eq_right he]
    by_cases hχ : χ (-1) = 1
    · have hp : χ (-1) ≠ (-1 : ℂ) ^ k := by rw [hχ, ho.neg_one_pow]; norm_num
      rw [ite_eq_left (hc.mpr hχ), sub_self, formula,
        ite_eq_right ((parityTest_iff K k).not.mpr hp)]
      norm_num
    · have hp := (hsign.resolve_left hχ).trans ho.neg_one_pow.symm
      have hm := Nat.odd_iff.mp ho
      have h₄ : gammaFour k = 0 := by
        simp [gammaFour, show k % 4 ≠ 0 by omega, show k % 4 ≠ 2 by omega]
      rw [ite_eq_right (hc.not.mpr hχ), sub_zero, formula,
        ite_eq_left ((parityTest_iff K k).mpr hp)]
      simp only [oddCharacterEuler, oddCycleEuler, singularCycleCount_T K, show k ≠ 2 by omega,
        false_and, ite_false, zero_add, h₄, zero_mul, add_zero]
      push_cast
      rw [hi, three_mul_singularCycleCount_neg_ST K, h3]
      ring

open Classical in
/-- The arithmetic sum over all characters trivial on `H`, including both parity
conventions, is computed by the ordinary intermediate-group orbit counts. -/
theorem twelve_mul_sum_formula_intermediate {k : ℕ} (hk : 3 ≤ k) (H : Subgroup (ZMod N)ˣ)
    (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α)) :
    12 * (∑ α : {α : (ZMod N)ˣ →* ℂˣ // H ≤ α.ker}, formula k (K α.val).contains) =
      (signedIntermediateEuler k H : ℚ) := by
  rw [← fixedSum_signedCharacterEuler, fixedSum, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro α _
  simpa only [MulChar.toUnitHom_eq, MulChar.ofUnitHom_eq, Equiv.apply_symm_apply] using
    twelve_formula_eq_signedEuler (K α.val) hk

open Classical in
/-- Summing over all characters yields the signed orbit expression at `Γ₁(N)`. -/
theorem twelve_mul_sum_formula {k : ℕ} (hk : 3 ≤ k)
    (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α)) :
    12 * (∑ α, formula k (K α).contains) =
      (signedIntermediateEuler k (⊥ : Subgroup (ZMod N)ˣ) : ℚ) := by
  rw [← twelve_mul_sum_formula_intermediate hk ⊥ K]
  congr 1
  exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun α : (ZMod N)ˣ →* ℂˣ ↦
    (bot_le : (⊥ : Subgroup (ZMod N)ˣ) ≤ α.ker)).symm _ _ (fun _ ↦ rfl)

end WeightTwoCusps.CharacterDimension
