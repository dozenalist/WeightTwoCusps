module

public import Eisenstein.CuspBasis.Matrix
public import Eisenstein.Weights.«7».Levels.«4».Characters.«3».Basis.Basis

/-! # The two singular-cusp rows for the weight-seven GP basis at level four -/

@[expose] public noncomputable section

open UpperHalfPlane TauCeti.EisensteinSeries
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein.Weight7.Level4.Char3

set_option backward.isDefEq.respectTransparency false

open Conrey.Level4.Char3 (character kernel primitive at_neg_one)

def representatives : Fin 2 → SL(2, ℤ) := ![ModularGroup.S, 1]

theorem representatives_cover : CoversSingularCusps kernel representatives := by
  unfold CoversSingularCusps
  decide +kernel

local notation "trivialChar" => (1 : DirichletCharacter ℂ 1)

def atZeroIndex : CharIndex 4 5 :=
  factorIndex 4 5 1 trivialChar character DirichletCharacter.isPrimitive_one_level_one
    primitive (by norm_num [at_neg_one, Tactic.modOne_apply]) (by decide)

def atInfinityIndex : CharIndex 4 5 :=
  factorIndex 4 5 1 character trivialChar primitive DirichletCharacter.isPrimitive_one_level_one
    (by norm_num [at_neg_one, Tactic.modOne_apply]) (by decide)

def correction (t : ℕ+) (ht : (t : ℕ) ∣ 4) :=
  (principalBoundaryCorrected (N := 4) t ht).choose

private theorem correction_coe (t : ℕ+) (ht : (t : ℕ) ∣ 4) :
    ⇑(correction t ht) = productFactor 2 trivialChar trivialChar t :=
  (principalBoundaryCorrected (N := 4) t ht).choose_spec.1

theorem correction_constant (t : ℕ+) (ht : (t : ℕ) ∣ 4) (γ : SL(2, ℤ)) :
    ModularForm.constantTermAt γ (correction t ht) =
      ((Rat.cast : ℚ → ℂ) ((-1 / 24) * (1 - (((γ 1 0).natAbs.gcd 4).gcd t : ℚ)^2 / (t : ℕ)))) :=
  (principalBoundaryCorrected (N := 4) t ht).choose_spec.2.2 γ

def column (t : ℕ+) (ht : (t : ℕ) ∣ 4) (a : CharIndex 4 5)
    (hχ : a.nebentypus = character.toUnitHom) : modFormCharSpace 7 character.toUnitHom := by
  refine ⟨(correction t ht).mul (a.form (by decide)), ?_⟩
  have hc := (principalBoundaryCorrected (N := 4) t ht).choose_spec.2.1
  have he : (1 : (ZMod 4)ˣ →* ℂˣ) * a.nebentypus = character.toUnitHom :=
    (one_mul a.nebentypus).trans hχ
  rw [← he]
  exact mul_mem_modFormCharSpace hc (a.form_mem_modFormCharSpace (by decide))

private theorem column_coe (t : ℕ+) (ht : (t : ℕ) ∣ 4) (a : CharIndex 4 5) (hχ) :
    ((column t ht a hχ).val : ℍ → ℂ) = ⇑(correction t ht) * ⇑(a.form (by decide)) := rfl

theorem column_constant (t : ℕ+) (ht : (t : ℕ) ∣ 4) (a : CharIndex 4 5) (hχ)
    (γ : SL(2, ℤ)) : ModularForm.constantTermAt γ (column t ht a hχ).val =
      ModularForm.constantTermAt γ (correction t ht) *
        ModularForm.constantTermAt γ (a.form (by decide)) :=
  constantTermAt_mul γ (correction t ht) (a.form (by decide))

theorem zeroCharacter : atZeroIndex.nebentypus = character.toUnitHom := by
  rw [CharIndex.nebentypus_def]
  simp [atZeroIndex, factorIndex, DirichletCharacter.changeLevel_one,
    DirichletCharacter.changeLevel_self]

theorem infinityCharacter : atInfinityIndex.nebentypus = character.toUnitHom := by
  rw [CharIndex.nebentypus_def]
  simp [atInfinityIndex, factorIndex, DirichletCharacter.changeLevel_one,
    DirichletCharacter.changeLevel_self]

/-- The four used products, in their one-based PARI order. -/
def columns : Fin 4 → modFormCharSpace 7 character.toUnitHom :=
  ![column 2 (by decide) atZeroIndex zeroCharacter,
    column 2 (by decide) atInfinityIndex infinityCharacter,
    column 4 (by decide) atZeroIndex zeroCharacter,
    column 4 (by decide) atInfinityIndex infinityCharacter]

theorem columns_coe (i : Fin 4) :
    ((columns i).val : ℍ → ℂ) = ![product1, product2, product3, product4] i := by
  have hz : ⇑(atZeroIndex.form (by decide)) = productFactor 5 trivialChar character 1 := by
    rw [CharIndex.form_def]
    exact (productFactor_eq_raised (N := 4) 5 trivialChar character 1 (by decide) (by decide)
      (by norm_num [at_neg_one, Tactic.modOne_apply])
      DirichletCharacter.isPrimitive_one_level_one).symm
  have hi : ⇑(atInfinityIndex.form (by decide)) = productFactor 5 character trivialChar 1 := by
    rw [CharIndex.form_def]
    exact (productFactor_eq_raised (N := 4) 5 character trivialChar 1 (by decide) (by decide)
      (by norm_num [at_neg_one, Tactic.modOne_apply])
      primitive).symm
  fin_cases i <;> simp [columns, column_coe, correction_coe, hz, hi,
    product1, product2, product3, product4]

/-- Rows are GP products 1–4, columns are the two catalogue vectors. -/
def coordinates : Matrix (Fin 4) (Fin 2) ℂ :=
  !![-8, 384; 2, 24; 16/3, -256; -2/3, -8]

/-- At each row, the constant of the supported weight-five factor occurs in
two products. It cancels with the indicated correction coefficients. -/
theorem boundary_check : productBoundaryMatrix representatives columns * coordinates = 0 := by
  have hz : ModularForm.constantTermAt 1 (atZeroIndex.form (by decide)) = 0 := by
    by_contra hn
    exact (by decide +kernel : ¬ AllowsDenominator atZeroIndex 4)
      (allowsDenominator_gcd_level _ (support_of_constantTermAt_ne_zero _ _ 1 hn))
  have hi : ModularForm.constantTermAt ModularGroup.S (atInfinityIndex.form (by decide)) = 0 := by
    by_contra hn
    exact (by decide +kernel : ¬ AllowsDenominator atInfinityIndex 1)
      (allowsDenominator_gcd_level _ (support_of_constantTermAt_ne_zero _ _ ModularGroup.S hn))
  let b (γ : SL(2, ℤ)) (t : ℕ+) (ht : (t : ℕ) ∣ 4) (a : CharIndex 4 5) :=
    ModularForm.constantTermAt γ (correction t ht) *
      ModularForm.constantTermAt γ (a.form (by decide))
  have row (a : Fin 2) : productBoundaryMatrix representatives columns a =
      ![b (representatives a) 2 (by decide) atZeroIndex,
        b (representatives a) 2 (by decide) atInfinityIndex,
        b (representatives a) 4 (by decide) atZeroIndex,
        b (representatives a) 4 (by decide) atInfinityIndex] := by
    funext i
    fin_cases i <;> first
      | exact column_constant _ _ _ zeroCharacter _
      | exact column_constant _ _ _ infinityCharacter _
  ext a j
  rw [Matrix.mul_apply, row, Fin.sum_univ_four]
  fin_cases a <;> fin_cases j <;>
    dsimp only [b, representatives, coordinates, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_succ, Matrix.cons_val_fin_one] <;>
    simp only [correction_constant] <;>
    norm_num [ModularGroup.S, Int.gcd, PNat.val_ofNat] at hz hi ⊢ <;>
    simp only [hz, hi, mul_zero, zero_mul, add_zero, zero_add] <;> ring

theorem sum_eq_catalogue (j : Fin 2) :
    productCombination (List.ofFn fun i ↦ (coordinates i j, ((columns i).val : ℍ → ℂ))) =
      forms j := by
  simp_rw [columns_coe]
  fin_cases j <;> rfl

theorem fourier_check : dual * (productFourierMatrix degrees columns * coordinates) = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [← productMatrixSum_coeff columns coordinates degrees, productMatrixSum_coe,
    sum_eq_catalogue]
  exact dual_coefficients i j

/-- The matrix constructor recovers both GP vectors in export order. -/
def matrixBasis : Module.Basis (Fin 2) ℂ (cuspFormsWithCharacter 7 character) :=
  productMatrixBasis columns coordinates kernel representatives representatives_cover degrees dual
    boundary_check fourier_check (dimensionFormula.trans arithmeticDimension).le

@[simp] theorem matrixBasis_apply (j : Fin 2) :
    ((matrixBasis j).val : ℍ → ℂ) = forms j := by
  rw [matrixBasis, productMatrixBasis_apply, sum_eq_catalogue]

end WeightTwoCusps.Eisenstein.Weight7.Level4.Char3
