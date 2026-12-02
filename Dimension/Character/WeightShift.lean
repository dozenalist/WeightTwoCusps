module

public import Dimension.Character.Formula
public import Dimension.Character.Space
public import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Tactic

/-! # Reduction to twelve initial weights and the quotient by the discriminant -/

@[expose] public section
open scoped ModularForm MatrixGroups
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

/-- Exact change in the arithmetic expression on raising weight by twelve. -/
def weightIncrement (k : ℕ) (contains : ZMod N → Bool) : ℚ :=
  if contains (-1) = decide (Even k) then
    indexTerm N - (if k = 2 ∧ trivialOnReductionKernel contains 1 then 1 else 0)
  else 0

theorem formula_add_twelve (k : ℕ) (contains : ZMod N → Bool) :
    formula (k + 12) contains = formula k contains + weightIncrement k contains := by
  have hpar : Even (k + 12) ↔ Even k := by simp only [Nat.even_iff]; omega
  have hfour : (k + 12) % 4 = k % 4 := by omega
  have hthree : (k + 12) % 3 = k % 3 := by omega
  simp only [formula, weightIncrement, hpar, gammaFour, gammaThree, hfour, hthree,
    show k + 12 ≠ 2 by omega, false_and, ite_false, zero_add, Nat.cast_add, Nat.cast_ofNat]
  split_ifs <;> ring

noncomputable def restrictWeightTwelve (N : ℕ) (A : ModularForm 𝒮ℒ 12) : ModularForm (Gamma1 N) 12 :=
  ModularForm.restrict (show (Gamma1 N).map (mapGL ℝ) ≤ 𝒮ℒ from fun _ ⟨g, _, hg⟩ ↦ ⟨g, hg⟩)
    A

/-- Multiplying by a level-one form preserves every nebentypus. -/
noncomputable def mulWeightTwelve (k : ℤ) (χ : DirichletCharacter ℂ N) (A : ModularForm 𝒮ℒ 12) :
    cuspFormsWithCharacter k χ →ₗ[ℂ] cuspFormsWithCharacter (k + 12) χ where
  toFun f := ⟨f.val.mulModularForm (restrictWeightTwelve N A), by
    apply mem_cuspFormsWithCharacter_iff.mpr
    intro g
    change ((⇑f.val * ⇑A) ∣[k + 12] (mapGL ℝ (g : SL(2, ℤ)))) =
      χ (Gamma0Map N g) • (⇑f.val * ⇑A)
    rw [ModularForm.mul_slash, (mem_cuspFormsWithCharacter_iff.mp f.property) g]
    have hA : ⇑A ∣[(12 : ℤ)] (mapGL ℝ (g : SL(2, ℤ))) = ⇑A := A.slash_action_eq' _ ⟨g.val, rfl⟩
    simp [hA, smul_mul_assoc]⟩
  map_add' f g := Subtype.ext (CuspForm.ext fun z ↦ add_mul (f.val z) (g.val z) _)
  map_smul' a f := Subtype.ext (CuspForm.ext fun z ↦ mul_assoc a (f.val z) _)

/-- Multiplication by the level-one discriminant preserves every nebentypus. -/
noncomputable def mulDiscriminant (k : ℤ) (χ : DirichletCharacter ℂ N) :
    cuspFormsWithCharacter k χ →ₗ[ℂ] cuspFormsWithCharacter (k + 12) χ :=
  mulWeightTwelve k χ (CuspForm.toModularFormₗ CuspForm.discriminant)

theorem mulDiscriminant_apply (k : ℤ) (f : cuspFormsWithCharacter k χ) (z : ℍ) :
    ((mulDiscriminant k χ f).val z) = f.val z * ModularForm.discriminant z := rfl

theorem mulDiscriminant_injective (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Function.Injective (mulDiscriminant k χ) := by
  intro f g h
  exact Subtype.ext (CuspForm.ext fun z ↦ mul_right_cancel₀ (ModularForm.discriminant_ne_zero z)
    (congrArg (fun F : cuspFormsWithCharacter (k + 12) χ ↦ F.val z) h))

/-- The quotient measures which cusp forms of the higher weight are new modulo `Δ`. -/
noncomputable abbrev discriminantQuotient (k : ℤ) (χ : DirichletCharacter ℂ N) :=
  cuspFormsWithCharacter (k + 12) χ ⧸ LinearMap.range (mulDiscriminant k χ)

theorem finrank_add_twelve (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (cuspFormsWithCharacter (k + 12 : ℕ) χ) =
      Module.finrank ℂ (cuspFormsWithCharacter k χ) +
        Module.finrank ℂ (discriminantQuotient k χ) := by
  have h := Submodule.finrank_quotient_add_finrank (LinearMap.range (mulDiscriminant k χ))
  rw [← (LinearEquiv.ofInjective _ (mulDiscriminant_injective k χ)).finrank_eq] at h
  have hk : ((k + 12 : ℕ) : ℤ) = (k : ℤ) + 12 := by omega
  rw [hk]
  exact h.symm.trans (Nat.add_comm _ _)

/-- A precise reduction of the all-weight dimension problem at a fixed level and character.
The quotient conditions include the exceptional weight-two principal character. -/
theorem finrank_eq_formula_iff_initial_and_quotient (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      (∀ k : ℕ, 2 ≤ k → k < 14 →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ∧
      (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (discriminantQuotient k χ) : ℚ) =
        weightIncrement k K.contains) := by
  have hshift (k : ℕ) :
      (Module.finrank ℂ (cuspFormsWithCharacter (k + 12 : ℕ) χ) : ℚ) =
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) +
          (Module.finrank ℂ (discriminantQuotient k χ) : ℚ) := by
    exact_mod_cast finrank_add_twelve k χ
  constructor
  · intro h
    refine ⟨fun k hk _ ↦ h k hk, fun k hk ↦ ?_⟩
    have hs := hshift k
    rw [h (k + 12) (by omega), formula_add_twelve, h k hk] at hs
    exact (add_left_cancel hs).symm
  · rintro ⟨hsmall, hquot⟩ k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h : k < 14
      · exact hsmall k hk h
      · obtain ⟨j, hj, rfl⟩ : ∃ j, 2 ≤ j ∧ k = j + 12 := ⟨k - 12, by omega, by omega⟩
        rw [hshift, ih j (by omega) hj, hquot j hj, formula_add_twelve]

end WeightTwoCusps.CharacterDimension
