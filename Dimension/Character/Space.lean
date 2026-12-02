module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import TauCeti.NumberTheory.ModularForms.Parity
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauCeti.NumberTheory.ModularForms.SturmBound

/-! # Analytic cusp forms with Dirichlet character, using Tau Ceti's diamond operators -/

@[expose] public section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup

namespace WeightTwoCusps

variable {N : ℕ}

/-- The simultaneous diamond eigenspace for a Mathlib Dirichlet character. -/
noncomputable abbrev cuspFormsWithCharacter (k : ℤ) (χ : DirichletCharacter ℂ N) :=
  cuspFormCharSpace k χ.toUnitHom

theorem mem_cuspFormsWithCharacter_iff {k : ℤ} {χ : DirichletCharacter ℂ N}
    {f : CuspForm (Gamma1 N) k} :
    f ∈ cuspFormsWithCharacter k χ ↔ ∀ γ : Gamma0 N,
      (f : ℍ → ℂ) ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) =
        χ (Gamma0Map N γ) • (f : ℍ → ℂ) := by
  simpa only [MulChar.coe_toUnitHom, MonoidHom.coe_toHomUnits] using
    mem_cuspFormCharSpace_iff_nebentypus k χ.toUnitHom f

theorem finrank_cuspFormsWithCharacter_of_parity {k : ℤ} {χ : DirichletCharacter ℂ N}
    (h : χ (-1) ≠ (-1 : ℂ) ^ k) : Module.finrank ℂ (cuspFormsWithCharacter k χ) = 0 := by
  rw [cuspFormsWithCharacter, TauCeti.cuspFormCharSpace_eq_bot_of_char_neg_one_ne
    (χ := χ.toUnitHom) (by simpa using h), finrank_bot]

noncomputable def cuspFormsTrivialEquiv (N : ℕ) [NeZero N] (k : ℤ) :
    cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N) ≃ₗ[ℂ] CuspForm (Gamma0 N) k := by
  have h : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by
    ext u
    simp
  rw [cuspFormsWithCharacter, h]
  exact TauCeti.cuspFormCharSpaceOneEquiv N k

end WeightTwoCusps
