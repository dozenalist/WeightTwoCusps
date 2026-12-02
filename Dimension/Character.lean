module

public import Dimension.Character.Input
public import Dimension.Character.EllipticOrder
public import Dimension.Character.EisensteinBoundary
public import Dimension.Character.Quadratic
public import Dimension.Character.RiemannRoch
public import Dimension.Character.WeightTwoFormula
public import Dimension.Character.GenusZeroLevels
public import Dimension.Character.CharacterValence
public import Dimension.Character.LevelTwo
public import Dimension.Character.LevelThree
public import Dimension.Character.OddLevelFour
public import Dimension.Character.OddDescent
public import Dimension.Character.SmallOrderDescent
public import Dimension.Character.RationalDescent
public import Dimension.Character.CharacterSum
public import Dimension.Character.DimensionBounds
public import Dimension.Character.HigherDivisor
public import Dimension.Character.FrickeGenus
public import Dimension.Character.GammaOneBoundary
public import Dimension.Character.FrickeCorrections
public import Dimension.Character.FrickeSections
public import Dimension.Character.FrickeSectionEquiv
public import Dimension.Character.FrickeDiscriminant
public import Dimension.Character.FrickePrincipalRemainder
public import Dimension.Character.General
public import Dimension.Character.LowerBoundIntegral
public import Dimension.Character.LowerBoundSections
public import Dimension.Character.LowerBoundSquare
import Mathlib.Tactic.Linarith

/-! # Dimension formulas for analytic cusp forms with Dirichlet character -/

public section

namespace WeightTwoCusps.CharacterDimension

open scoped MatrixGroups in
open Classical CongruenceSubgroup in
/-- An upper bound for every character and one lower bound on the full cusp
space at Γ₁(N) give the exact individual dimensions. -/
theorem finrank_eq_formula_of_upper_bounds {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α))
    (hu : ∀ α, (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) ≤ formula k (K α).contains)
    (hl : (signedIntermediateEuler k (⊥ : Subgroup (ZMod N)ˣ) : ℚ) ≤
      12 * Module.finrank ℂ (CuspForm (Gamma1 N) k)) (α : (ZMod N)ˣ →* ℂˣ) :
    (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) = formula k (K α).contains := by
  apply finrank_cuspFormCharSpace_eq_of_bounds k _ hu _ α
  have h := twelve_mul_sum_formula hk K
  linarith

open scoped MatrixGroups in
open CongruenceSubgroup ModularGroup in
/-- The independent-family statement of the upstream Γ₁ modular-form lower bound. -/
abbrev GammaOneIndependentFamily (N k : ℕ) : Prop :=
  ∃ (d : ℕ) (f : Fin d → ModularForm (Gamma1 N) (k : ℤ)), LinearIndependent ℂ f ∧
    (k - 1) * (Gamma1 N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index +
        6 * Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
          ((Subgroup.zpowers T ⊔ Subgroup.zpowers (-1) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ))) ≤
      12 * d

open scoped MatrixGroups in
open CongruenceSubgroup ModularGroup in
/-- The independent family constructed in the FLT repository at Γ₁(N) suffices
to turn the individual upper bounds into the exact cusp dimensions. -/
theorem finrank_eq_formula_of_gamma1_family {N : ℕ} [NeZero N] {k : ℕ} (hk : 3 ≤ k)
    (hN : 5 ≤ N) (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α))
    (hu : ∀ α, (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) ≤ formula k (K α).contains)
    (family : GammaOneIndependentFamily N k) (α : (ZMod N)ˣ →* ℂˣ) :
    (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) = formula k (K α).contains := by
  apply finrank_eq_formula_of_upper_bounds hk K hu _ α
  obtain ⟨d, f, hf, h⟩ := family
  have hd : d ≤ Module.finrank ℂ (ModularForm (Gamma1 N) k) := by
    simpa using hf.fintype_card_le_finrank
  let c := Nat.card (DoubleCoset.Quotient (Gamma1 N : Set SL(2, ℤ))
    (projectiveClosure (Subgroup.zpowers T) : Set SL(2, ℤ)))
  have hb : (k - 1) * gamma1ProjectiveIndex N + 6 * c ≤
      12 * (Module.finrank ℂ (CuspForm (Gamma1 N) k) + c) := by
    have hh := h.trans (Nat.mul_le_mul_left 12 hd)
    rwa [finrank_modular_gamma1_eq_cusp_add k hk hN] at hh
  have hq : (((k : ℚ) - 1) * gamma1ProjectiveIndex N + 6 * c) ≤
      12 * ((Module.finrank ℂ (CuspForm (Gamma1 N) k) : ℚ) + c) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ k by omega),
      Nat.cast_one, Nat.cast_ofNat] using (Nat.cast_le (α := ℚ)).mpr hb
  rw [signedIntermediateEuler_bot k hN]
  change (((((k : ℤ) - 1) * (gamma1ProjectiveIndex N : ℤ) - 6 * (c : ℤ)) : ℤ) : ℚ) ≤ _
  push_cast
  linarith

/-- At N ≥ 5, upper bounds for the initial weights and the published Γ₁ lower
bound suffice for every character and every weight at least two. -/
theorem finrank_eq_formula_of_initial_upper_bounds {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α))
    (hu : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → ∀ α,
      (Module.finrank ℂ (cuspFormCharSpace k α) : ℚ) ≤ formula k (K α).contains)
    (family : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → GammaOneIndependentFamily N k)
    (α : (ZMod N)ˣ →* ℂˣ) : ∀ k : ℕ, 2 ≤ k →
      (Module.finrank ℂ (cuspFormsWithCharacter k (MulChar.ofUnitHom α)) : ℚ) =
        formula k (K α).contains := by
  apply (finrank_eq_formula_iff_weights_three_to_sixteen (K α)).mpr
  intro k hk hu' _
  have ha : (MulChar.ofUnitHom α).toUnitHom = α := MulChar.equivToUnitHom.apply_symm_apply α
  rw [cuspFormsWithCharacter, ha]
  exact finrank_eq_formula_of_gamma1_family hk hN K (hu k hk hu') (family k hk hu') α

open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff in
/-- Checking the local corrections on the Γ₀ Fricke field in the initial
compatible weights and constructing the Γ₁ independent families suffice for
the character formula at every weight and every level ≥ 5. -/
theorem finrank_eq_formula_of_initial_fricke_corrections {N : ℕ} [NeZero N] (hN : 5 ≤ N)
    (K : ∀ α : (ZMod N)ˣ →* ℂˣ, CharacterKernel (MulChar.ofUnitHom α))
    (hlocal : ∀ (k : ℕ), 3 ≤ k → k ≤ 16 → ∀ α, (MulChar.ofUnitHom α) (-1) = (-1 : ℂ)^k →
      ∃ (A : modFormCharSpace (k : ℤ) (MulChar.ofUnitHom α).toUnitHom) (hA : A ≠ 0),
        FrickeCorrectionIdentity (FractionRing (ModularCurve.LevelN.ring N)) (K α) A hA)
    (family : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → GammaOneIndependentFamily N k)
    (α : (ZMod N)ˣ →* ℂˣ) : ∀ k : ℕ, 2 ≤ k →
      (Module.finrank ℂ (cuspFormsWithCharacter k (MulChar.ofUnitHom α)) : ℚ) =
        formula k (K α).contains := by
  apply finrank_eq_formula_of_initial_upper_bounds hN K _ family α
  intro k hk hmax β
  have hβ : (MulChar.ofUnitHom β).toUnitHom = β := MulChar.equivToUnitHom.apply_symm_apply β
  change (Module.finrank ℂ (cuspFormCharSpace k β) : ℚ) ≤ _
  conv_lhs => rw [← hβ]
  change (Module.finrank ℂ (cuspFormsWithCharacter k (MulChar.ofUnitHom β)) : ℚ) ≤ _
  by_cases hp : (MulChar.ofUnitHom β) (-1) = (-1 : ℂ)^k
  · obtain ⟨A, hA, h⟩ := hlocal k hk hmax β hp
    exact finrank_le_formula_of_fricke_corrections _ (K β) hk hp A hA h
  · rw [finrank_cuspFormsWithCharacter_of_parity (by simpa using hp), Nat.cast_zero,
      formula, ite_eq_right ((parityTest_iff (K β) k).not.mpr hp)]

/-- The dimension formula at level four, for every Dirichlet character. -/
theorem finrank_eq_formula_levelFour {χ : DirichletCharacter ℂ 4} (K : CharacterKernel χ)
    (k : ℕ) (hk : 2 ≤ k) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  by_cases hχ : χ = 1
  · subst χ
    rw [formula_independent_of_kernel k K (CharacterKernel.trivial 4)]
    exact finrank_eq_formula_principal_genusZero (N := 4) (by decide) k hk
  · exact finrank_eq_formula_levelFour_nonprincipal K hχ k hk

open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff in
/-- For a single character at any positive level, it suffices to compute
its local remainders in the compatible weights from three to sixteen. -/
theorem finrank_eq_formula_of_initial_character_corrections {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (hlocal : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → χ (-1) = (-1 : ℂ)^k →
      ∃ (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0),
        FrickeCorrectionIdentity (FractionRing (ModularCurve.LevelN.ring N)) K A hA) :
    ∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  apply (finrank_eq_formula_iff_weights_three_to_sixteen K).mpr
  intro k hk hu hp
  obtain ⟨A,hA,h⟩ := hlocal k hk hu hp
  exact finrank_eq_formula_of_fricke_corrections _ K hk hp A hA h

open scoped P2MW.S_ModularCurve_LevelN_exists_linearMap_regularDifferentials_mdifferentiable.ModularCurve.LevelN.HolDiff in
/-- The arithmetic dimension formula at every positive level for the
principal character in all positive weights divisible by twelve. -/
theorem finrank_eq_formula_principal_twelve (N u : ℕ) [NeZero N] (hu : 0 < u) :
    (Module.finrank ℂ (cuspFormsWithCharacter (12*u : ℕ) (1 : DirichletCharacter ℂ N)) : ℚ) =
      formula (12*u) (CharacterKernel.trivial N).contains := by
  let F := FractionRing (ModularCurve.LevelN.ring N)
  have hk : 3 ≤ 12*u := by omega
  have hp : (1 : DirichletCharacter ℂ N) (-1) = (-1 : ℂ)^(12*u) := by
    rw [MulChar.one_apply isUnit_one.neg, pow_mul]
    norm_num
  obtain ⟨A,hA⟩ := exists_referenceForm (χ := (1 : DirichletCharacter ℂ N))
    (k := ((12*u : ℕ) : ℤ)) (by exact_mod_cast hk) (by rwa [zpow_natCast])
  exact finrank_eq_formula_of_fricke_corrections F (CharacterKernel.trivial N) hk hp A hA
    (fricke_corrections_principal_twelve F u A hA)

open scoped MatrixGroups in
open CongruenceSubgroup ModularGroup in
/-- Quer's ordinary intermediate-level dimensions and equality of Galois-conjugate
dimensions in the initial compatible weights imply the formula in every weight. -/
theorem finrank_eq_formula_of_initial_intermediate {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (hconj : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → χ (-1) = (-1 : ℂ) ^ k →
      ∀ β : (ZMod N)ˣ →* ℂˣ, β.ker = χ.toUnitHom.ker →
        Module.finrank ℂ (cuspFormCharSpace k β) = Module.finrank ℂ (cuspFormsWithCharacter k χ))
    (hrr : ∀ k : ℕ, 3 ≤ k → k ≤ 16 → χ (-1) = (-1 : ℂ) ^ k →
      ∀ H : Subgroup (ZMod N)ˣ, χ.toUnitHom.ker ≤ H →
        12 * (Module.finrank ℂ (CuspForm (gammaH H) k) : ℤ) =
          if Even k then
            evenCycleEuler k (gammaH H).index (Nat.card (cycles (gammaH H) S))
              (Nat.card (cycles (gammaH H) (S * T))) (Nat.card (cycles (gammaH H) T))
          else oddIntermediateEuler k H - oddIntermediateEuler k (addMinusOne H)) :
    ∀ k : ℕ, 2 ≤ k →
      (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  apply (finrank_eq_formula_iff_weights_three_to_sixteen K).mpr
  intro k hk hu hp
  rcases Nat.even_or_odd k with he | ho
  · exact finrank_eq_formula_of_even_intermediate K hk he (hp.trans he.neg_one_pow)
      (hconj k hk hu hp) fun H hH ↦ by simpa only [ite_eq_left he] using hrr k hk hu hp H hH
  · exact finrank_eq_formula_of_odd_intermediate K hk ho (hp.trans ho.neg_one_pow)
      (hconj k hk hu hp) fun H hH ↦ by
        simpa only [ite_eq_right (Nat.not_even_iff_odd.mpr ho)] using hrr k hk hu hp H hH

/-- It suffices to compute the full modular-form dimension in the compatible
weights from three through sixteen. The singular-cusp contribution is explicit. -/
theorem finrank_eq_formula_iff_initial_modForm_dimensions {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      ∀ k : ℕ, 3 ≤ k → k ≤ 16 → χ (-1) = (-1 : ℂ) ^ k →
        (Module.finrank ℂ (modFormCharSpace k χ.toUnitHom) : ℚ) =
          formula k K.contains + cuspTerm K.contains := by
  rw [finrank_eq_formula_iff_weights_three_to_sixteen K]
  have h (k : ℕ) (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
      (Module.finrank ℂ (modFormCharSpace k χ.toUnitHom) : ℚ) =
        Module.finrank ℂ (cuspFormsWithCharacter k χ) + (cuspTerm K.contains : ℚ) := by
    exact_mod_cast finrank_modFormCharSpace_eq_cusp_add (k := (k : ℤ)) K
      (by exact_mod_cast hk) (by simpa using hp)
  constructor
  · intro hs k hk hu hp
    rw [h k hk hp, hs k hk hu hp]
  · intro hm k hk hu hp
    exact add_right_cancel ((h k hk hp).symm.trans (hm k hk hu hp))

end WeightTwoCusps.CharacterDimension
