module

public import Eisenstein.CuspProduct.CuspRepresentatives
public import Eisenstein.Tactic.Basis

/-! # Matrix certificates for linear combinations of modular products

The columns of `C` give the proposed vectors in product order. Boundary and
Fourier evaluations are rows, so their values on the vectors are `B * C` and
`A * C`. The same coordinate column is used for all three constructions.
-/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open CongruenceSubgroup Module UpperHalfPlane

namespace WeightTwoCusps.Eisenstein

variable {N p d : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}
variable {ι ρ : Type*}

/-- Boundary values of the individual products at the listed cusps. -/
def productBoundaryMatrix (R : ι → SL(2, ℤ)) (P : Fin p → modFormCharSpace k χ.toUnitHom) :
    Matrix ι (Fin p) ℂ := fun a i ↦ ModularForm.constantTermAt (R a) (P i).val

/-- Selected Fourier coefficients of the individual products. -/
def productFourierMatrix (rows : ρ → ℕ) (P : Fin p → modFormCharSpace k χ.toUnitHom) :
    Matrix ρ (Fin p) ℂ := fun t i ↦ (qExpansion 1 ((P i).val : ℍ → ℂ)).coeff (rows t)

variable (P : Fin p → modFormCharSpace k χ.toUnitHom) (C : Matrix (Fin p) (Fin d) ℂ)

/-- The modular form specified by the `j`th coordinate column. -/
def productMatrixSum (j : Fin d) : modFormCharSpace k χ.toUnitHom :=
  ⟨modularProductSum (List.ofFn fun i ↦ (C i j, (P i).val)),
    modularProductSum_mem χ _ (by
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact (P i).property)⟩

omit [NeZero N] in
theorem productMatrixSum_coe (j : Fin d) :
    ((productMatrixSum P C j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, ((P i).val : ℍ → ℂ))) := by
  change ⇑(modularProductSum _) = _
  simp only [modularProductSum, productCombination, List.map_ofFn, Function.comp_def, Fin.sum_ofFn]
  ext z
  simp

theorem productMatrixSum_constantTerm (R : ι → SL(2, ℤ)) (a : ι) (j : Fin d) :
    ModularForm.constantTermAt (R a) (productMatrixSum P C j).val =
      (productBoundaryMatrix R P * C) a j := by
  rw [productMatrixSum, constantTermAt_modularProductSum]
  simp only [List.map_ofFn, Function.comp_def, Fin.sum_ofFn, Matrix.mul_apply,
    productBoundaryMatrix, mul_comm]

omit [NeZero N] in
theorem productMatrixSum_coeff (rows : ρ → ℕ) (t : ρ) (j : Fin d) :
    (qExpansion 1 ((productMatrixSum P C j).val : ℍ → ℂ)).coeff (rows t) =
      (productFourierMatrix rows P * C) t j := by
  rw [productMatrixSum_coe, qExpansion_productCombination]
  · simp only [List.map_ofFn, Function.comp_def, Fin.sum_ofFn, map_sum, PowerSeries.coeff_smul,
      smul_eq_mul, Matrix.mul_apply, productFourierMatrix, mul_comm]
  · intro u hu
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hu
    exact ModularFormClass.analyticAt_cuspFunction_zero (P i).val one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)

variable (K : CharacterKernel χ) (R : ι → SL(2, ℤ)) (hR : CoversSingularCusps K R)

include hR in
/-- All GP vectors are cusp forms precisely when the boundary matrix kills
their coordinate matrix. This tests cancellation after taking the sum. -/
theorem productMatrix_cuspidal_iff :
    (∀ j, (productMatrixSum P C j).val ∈ ModularForm.cuspFormSubmodule (Gamma1 N) k) ↔
      productBoundaryMatrix R P * C = 0 := by
  constructor
  · intro h
    ext a j
    exact (productMatrixSum_constantTerm P C R a j).symm.trans
      ((mem_cuspFormSubmodule_iff_representatives K R hR _).mp (h j) a)
  · intro h j
    apply (mem_cuspFormSubmodule_iff_representatives K R hR _).mpr
    intro a
    rw [productMatrixSum_constantTerm, h, Matrix.zero_apply]

/-- Bundle the `j`th product sum after checking the single boundary identity. -/
def cuspFormOfProductMatrix (hB : productBoundaryMatrix R P * C = 0) (j : Fin d) :
    cuspFormsWithCharacter k χ :=
  cuspFormOfProductSum χ _ (productMatrixSum P C j).property
    ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero _).mp
      ((productMatrix_cuspidal_iff P C K R hR).mpr hB j))

@[simp] theorem cuspFormOfProductMatrix_coe (hB : productBoundaryMatrix R P * C = 0) (j : Fin d) :
    ((cuspFormOfProductMatrix P C K R hR hB j).val : ℍ → ℂ) =
      ((productMatrixSum P C j).val : ℍ → ℂ) := rfl

/-- A left inverse for the selected Fourier minor and a dimension
bound certify exactly the supplied coordinate columns as a basis. -/
def productMatrixBasis (rows : Fin d → ℕ) (D : Matrix (Fin d) (Fin d) ℂ)
    (hB : productBoundaryMatrix R P * C = 0)
    (hD : D * (productFourierMatrix rows P * C) = 1)
    (hbound : finrank ℂ (cuspFormsWithCharacter k χ) ≤ d) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter k χ) := by
  apply productBasisOfDualBound (fun j ↦ ((productMatrixSum P C j).val : ℍ → ℂ)) rows D
  · exact fun j ↦ ⟨cuspFormOfProductMatrix P C K R hR hB j, rfl⟩
  · intro i j
    simp_rw [productMatrixSum_coeff P C rows]
    rw [← Matrix.mul_apply, hD]
  · exact hbound

@[simp] theorem productMatrixBasis_apply (rows : Fin d → ℕ)
    (D : Matrix (Fin d) (Fin d) ℂ) (hB hD hbound) (j : Fin d) :
    ((productMatrixBasis P C K R hR rows D hB hD hbound j).val : ℍ → ℂ) =
      productCombination (List.ofFn fun i ↦ (C i j, ((P i).val : ℍ → ℂ))) := by
  unfold productMatrixBasis
  rw [productBasisOfDualBound_apply, productMatrixSum_coe]

end WeightTwoCusps.Eisenstein
