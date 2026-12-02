module

public import Eisenstein.CuspBasis.Simps
public import Eisenstein.Weights.«12».Levels.«1».Characters.«1».Basis.Basis
public import Eisenstein.Tactic.Coefficient
public import Eisenstein.Characters.«8»

/-! # Checks for generated cusp basis prefix theorems -/

@[expose] public noncomputable section

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane

namespace WeightTwoCusps.Eisenstein.CuspBasis.SimpsTests

open Weight12.Level1.Char1

attribute [local cusp_basis_prefix] bundled_form

@[cusp_basis_simps] def deltaBasis :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1)) := basis

example : deltaBasis 0 = levelOneDelta := deltaBasis_0

example : (qExpansion 1 ((deltaBasis 0).val : ℍ → ℂ)).coeff 2 = -24 := by
  exact (coeff_of_prefix deltaBasis_0_first_coeffs 2 (by decide)).trans (by norm_num)

example : first_coeffs 3 ((deltaBasis 0).val : ℍ → ℂ) = [0, 1, -24] := by
  eisenstein_coeff

@[cusp_basis_simps] def parameterBasis {N : ℕ} [NeZero N] {k : ℤ}
    (χ : DirichletCharacter ℂ N) (v : Fin 1 → ℍ → ℂ) (rows : Fin 1 → ℕ)
    (dual : Matrix (Fin 1) (Fin 1) ℂ)
    (mem : ∀ j, ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = v j)
    (cert : ∀ i j, ∑ t, dual i t * (qExpansion 1 (v j)).coeff (rows t) =
      (1 : Matrix (Fin 1) (Fin 1) ℂ) i j)
    (bound : Module.finrank ℂ (cuspFormsWithCharacter k χ) ≤ 1) (xs : List ℂ)
    (_h : first_coeffs 100 (v 0) = xs) :
    Module.Basis (Fin 1) ℂ (cuspFormsWithCharacter k χ) :=
  productBasisOfDualBound v rows dual mem cert bound

#check parameterBasis_0
#check parameterBasis_0_first_coeffs

private abbrev χ₈ := Conrey.Level8.Char3.character
private abbrev trivialOne := (1 : DirichletCharacter ℂ 1)

private def oddProduct (t : ℕ+) : ℍ → ℂ :=
  productColumn 3 1 (productFactor 1 trivialOne χ₈ 1) (productFactor 2 trivialOne trivialOne t)

private def oddSum : ℍ → ℂ := productCombination [(7, oddProduct 2), (-7, oddProduct 4),
  (2, oddProduct 8)]

private abbrev oddVec : Fin 1 → ℍ → ℂ := fun _ ↦ oddSum

@[cusp_basis_simps] private def oddBasis
    (mem : ∀ j, ∃ f : cuspFormsWithCharacter 3 χ₈, (f.val : ℍ → ℂ) = oddVec j)
    (cert : ∀ i j : Fin 1, ∑ t : Fin 1, (1 : Matrix (Fin 1) (Fin 1) ℂ) i t *
      (qExpansion 1 (oddVec j)).coeff 1 = (1 : Matrix (Fin 1) (Fin 1) ℂ) i j)
    (bound : Module.finrank ℂ (cuspFormsWithCharacter 3 χ₈) ≤ 1) :=
  productBasisOfDualBound (χ := χ₈) oddVec (fun _ ↦ 1) 1 mem cert bound

example (mem cert bound) : (qExpansion 1 ((oddBasis mem cert bound 0).val : ℍ → ℂ)).coeff 99 =
    -70 := by eisenstein_coeff

end WeightTwoCusps.Eisenstein.CuspBasis.SimpsTests
