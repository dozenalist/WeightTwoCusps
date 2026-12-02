module

public import Dimension.Character.Space
public import Eisenstein.ProductBasisForm
public import Eisenstein.Tactic.Coefficient
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

/-! # The PARI weight-twelve product basis at level one

In the first-coefficient normalization the column is
`(200/3) F₄ F₈ − 147 F₆²`. Its constant vanishes and its first coefficient is one.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane CongruenceSubgroup TauCeti.EisensteinSeries
open scoped ModularForm MatrixGroups

namespace LevelOne

abbrev unitChar := (1 : DirichletCharacter ℂ 1)

abbrev levelOneE (k : ℕ) (hk : 3 ≤ (k : ℤ)) :=
  normalizedCharEisensteinSeriesMFRaise (N := 1) (k := k) unitChar unitChar 1 hk (by decide)

def deltaModular : ModularForm (Gamma1 1) 12 :=
  (200 / 3 : ℂ) • ModularForm.mcast (b := 12) (by decide)
      ((levelOneE 4 (by decide)).mul (levelOneE 8 (by decide))) +
  (-147 : ℂ) • ModularForm.mcast (b := 12) (by decide)
      ((levelOneE 6 (by decide)).mul (levelOneE 6 (by decide)))

private theorem delta_qExpansion :
    qExpansion 1 deltaModular =
      (200 / 3 : ℂ) • (qExpansion 1 (levelOneE 4 (by decide)) *
        qExpansion 1 (levelOneE 8 (by decide))) +
      (-147 : ℂ) • (qExpansion 1 (levelOneE 6 (by decide)) *
        qExpansion 1 (levelOneE 6 (by decide))) := by
  rw [deltaModular, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1)]
  simp only [FunLike.coe_smul]
  rw [ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1),
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map 1)]
  simp only [ModularForm.coe_mcast, ModularForm.qExpansion_mul one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 1)]

private theorem combination_coeffs (A B C : PowerSeries ℂ)
    (hA : A.coeff 0 = 1 / 240) (hB : B.coeff 0 = -(1 / 504)) (hC : C.coeff 0 = 1 / 480)
    (hA' : A.coeff 1 = 1) (hB' : B.coeff 1 = 1) (hC' : C.coeff 1 = 1) :
    let f := (200 / 3 : ℂ) • (A * C) + (-147 : ℂ) • (B * B)
    f.coeff 0 = 0 ∧ f.coeff 1 = 1 := by
  dsimp only
  norm_num [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    -PowerSeries.coeff_zero_eq_constantCoeff, hA, hB, hC, hA', hB', hC']

theorem delta_coeffs : (qExpansion 1 deltaModular).coeff 0 = 0 ∧
    (qExpansion 1 deltaModular).coeff 1 = 1 := by
  have h40 : (qExpansion 1 (levelOneE 4 (by decide))).coeff 0 = 1 / 240 := by eisenstein_coeff
  have h60 : (qExpansion 1 (levelOneE 6 (by decide))).coeff 0 = -(1 / 504) := by eisenstein_coeff
  have h80 : (qExpansion 1 (levelOneE 8 (by decide))).coeff 0 = 1 / 480 := by eisenstein_coeff
  have h41 : (qExpansion 1 (levelOneE 4 (by decide))).coeff 1 = 1 := by eisenstein_coeff
  have h61 : (qExpansion 1 (levelOneE 6 (by decide))).coeff 1 = 1 := by eisenstein_coeff
  have h81 : (qExpansion 1 (levelOneE 8 (by decide))).coeff 1 = 1 := by eisenstein_coeff
  rw [delta_qExpansion]
  exact combination_coeffs _ _ _ h40 h60 h80 h41 h61 h81

def deltaCusp : CuspForm 𝒮ℒ 12 :=
  ModularForm.toCuspForm (deltaModular.copy deltaModular rfl TauCeti.Gamma1_one_map_eq_SL.symm)
    delta_coeffs.1

end LevelOne

open LevelOne

/-- The Eisenstein product combination as a cusp form with trivial character. -/
def levelOneDelta : cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  let F : CuspForm (Gamma1 1) 12 := deltaCusp.copy deltaCusp rfl TauCeti.Gamma1_one_map_eq_SL
  refine ⟨F, ?_⟩
  have h : unitChar.toUnitHom = 1 := by ext u; simp
  change F ∈ cuspFormCharSpace 12 unitChar.toUnitHom
  rw [h]
  apply (TauCeti.mem_cuspFormCharSpace_one_iff _).mpr
  rintro γ ⟨g, _, rfl⟩
  exact deltaCusp.slash_action_eq' _ ⟨g, rfl⟩

/-- Normalization of the column certified by the Fourier expansions of both products. -/
theorem levelOneDelta_coeff_one : (qExpansion 1 (levelOneDelta.val : ℍ → ℂ)).coeff 1 = 1 :=
  LevelOne.delta_coeffs.2

private theorem factor_eq_levelOneE (k : ℕ+) (hk : 3 ≤ ((k : ℕ) : ℤ)) (he : Even (k : ℕ)) :
    productFactor k unitChar unitChar 1 = (levelOneE k hk : ℍ → ℂ) := by
  have hpar : unitChar (-1) * unitChar (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    rw [MulChar.one_apply isUnit_one.neg, one_mul, he.neg_one_pow]
  rw [productFactor, ite_eq_right (by omega), dite_eq_left hpar]
  exact series_eq_raised k 1 unitChar unitChar hk (by decide) hpar
    DirichletCharacter.isPrimitive_one_level_one

/-- The actual coordinates returned by `ep_basis(1,12,1)` agree with the bundled cusp form. -/
theorem levelOneDelta_formula :
    (levelOneDelta.val : ℍ → ℂ) = productCombination [
      (cyclotomicValue 1 [200 / 3], productColumn 12 1
        (productFactor 4 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1)
        (productFactor 8 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1)),
      (cyclotomicValue 1 [-147], productColumn 12 1
        (productFactor 6 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1)
        (productFactor 6 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) 1))] := by
  rw [factor_eq_levelOneE 4 (by decide) (by decide), factor_eq_levelOneE 8 (by decide) (by decide),
    factor_eq_levelOneE 6 (by decide) (by decide)]
  have hc : cyclotomicValue 1 [200 / 3] = (200 / 3 : ℂ) := by norm_num [cyclotomicValue]
  have hd : cyclotomicValue 1 [-147] = (-147 : ℂ) := by norm_num [cyclotomicValue]
  simp only [productCombination, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, productColumn_one, hc, hd]
  rfl

end WeightTwoCusps.Eisenstein
