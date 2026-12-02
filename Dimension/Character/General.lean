module

public import Dimension.Character.FrickeEllipticPlaceSums
public import Dimension.Character.FrickeEllipticSums
public import Dimension.Character.WeightTwoFormula

/-! # The dimension of cusp forms on Γ₀(N) with character

The character divisor in the Γ₀-fixed Fricke field identifies the analytic
space with a Riemann–Roch space. Its degree is computed by the cusp and
elliptic sums. Weight two uses the independent period computation.
-/

public section

open ModularCurve.LevelN
namespace WeightTwoCusps.CharacterDimension

/-- Combining the cusp and elliptic sums gives the character divisor correction. -/
theorem frickeCorrectionIdentity {N : ℕ} [NeZero N] (E : Type*) [Field E] [Algebra ℂ E]
    [Algebra (ring N) E] [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
    (hN : 2 ≤ N) {χ : DirichletCharacter ℂ N} {k : ℕ} (K : CharacterKernel χ)
    (hp : χ (-1) = (-1 : ℂ)^k) (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) :
    FrickeCorrectionIdentity E K A hA :=
  frickeCorrectionIdentity_of_elliptic_sums E K A hA
    (fricke_ellipticTwo_places_sum N E hN K hp A hA)
    (fricke_ellipticThree_places_sum N E hN K hp A hA)

open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff in
/-- The Cohen–Oesterlé formula for analytic cusp forms, including characters
induced from a proper divisor of the level and both parities. -/
theorem finrank_eq_formula {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  by_cases hN : N = 1
  · subst N
    obtain rfl := DirichletCharacter.level_one χ
    have h := finrank_eq_cuspDim_levelOne K k hk
    rw [cuspDim, formula_independent_of_kernel k K (CharacterKernel.trivial 1),
      formula_levelOne k hk, Nat.floor_natCast] at h
    rw [h, formula_independent_of_kernel k K (CharacterKernel.trivial 1), formula_levelOne k hk]
  rcases eq_or_lt_of_le hk with rfl | hk
  · exact finrank_eq_formula_weightTwo K
  by_cases hp : χ (-1) = (-1 : ℂ) ^ k
  · let E := FractionRing (ModularCurve.LevelN.ring N)
    obtain ⟨A, hA⟩ := exists_referenceForm (k := (k : ℤ)) (χ := χ)
      (by exact_mod_cast hk) (by rwa [zpow_natCast])
    have hN' : 2 ≤ N := by
      have := NeZero.pos N
      omega
    apply finrank_eq_formula_of_fricke_corrections E K hk hp A hA
    exact frickeCorrectionIdentity E hN' K hp A hA
  · rw [finrank_cuspFormsWithCharacter_of_parity (by simpa using hp), Nat.cast_zero,
      formula, ite_eq_right ((parityTest_iff K k).not.mpr hp)]

/-- The executable character-kernel formula gives the natural-number dimension. -/
theorem finrank_eq_cuspDim {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (k : ℕ) (hk : 2 ≤ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) = cuspDim k hk K := by
  rw [cuspDim, ← finrank_eq_formula K k hk, Nat.floor_natCast]

/-- The classical character-value and conductor formula in compatible parity. -/
theorem finrank_eq_cohenOesterle {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (k : ℕ) (hk : 2 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℂ) = cohenOesterle k χ := by
  let K := CharacterKernel.ofCharacter χ
  rw [← formula_eq_cohenOesterle K hp, ← finrank_eq_formula K k hk, Rat.cast_natCast]

end WeightTwoCusps.CharacterDimension
