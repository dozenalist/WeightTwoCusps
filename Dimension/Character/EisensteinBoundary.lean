module

public import Dimension.Character.BoundaryValues
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Congruence
import Mathlib.Tactic

/-! # Interpolation of boundary values in a diamond eigenspace

Tau Ceti's primitive residue-class Eisenstein series have explicit values at every
cusp. Weighting each primitive row by half its prescribed value accounts for the
two signed rows, including when they coincide. Uniqueness inside the primitive
Eisenstein space gives the desired slash law and descent to the character space.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane ModularForm
open TauCeti.EisensteinSeries EisensteinSeries

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℤ}

private abbrev bottomRow (N : ℕ) (g : SL(2, ℤ)) : Fin 2 → ZMod N :=
  ![0, 1] ᵥ* (reduction N g)

omit [NeZero N] in
private theorem bottomRow_apply (g : SL(2, ℤ)) (i : Fin 2) :
    bottomRow N g i = (g 1 i : ZMod N) := by
  simp [bottomRow, vecMul, dotProduct, Fin.sum_univ_two, reduction]

omit [NeZero N] in
private theorem boundary_eq_of_bottomRow {B : SL(2, ℤ) → ℂ} (hB : IsBoundaryData χ B)
    {g h : SL(2, ℤ)} (hr : bottomRow N g = bottomRow N h) : B g = B h := by
  let t := h * g⁻¹
  have same : bottomRow N t = ![0, 1] := by
    change (![0, 1] : Fin 2 → ZMod N) ᵥ* (reduction N (h * g⁻¹)).val = _
    rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, ← vecMul_vecMul]
    change bottomRow N h ᵥ* (reduction N g⁻¹).val = _
    rw [← hr]
    have hm : (reduction N g).val * (reduction N g⁻¹).val = 1 := by
      change (reduction N g * reduction N g⁻¹).val = _
      rw [← map_mul, mul_inv_cancel, map_one, Matrix.SpecialLinearGroup.coe_one]
    rw [bottomRow, vecMul_vecMul, hm, vecMul_one]
  have h₀ : (t 1 0 : ZMod N) = 0 := (bottomRow_apply t 0).symm.trans (congrFun same 0)
  have h₁ : (t 1 1 : ZMod N) = 1 := (bottomRow_apply t 1).symm.trans (congrFun same 1)
  have hdet := congrArg (Int.cast : ℤ → ZMod N) t.det_coe
  simp only [det_fin_two, Int.cast_sub, Int.cast_mul, Int.cast_one, h₀, h₁,
    mul_one, mul_zero, sub_zero] at hdet
  let j := t 0 1
  let a := ModularGroup.T ^ (-j) * t
  have ha : a ∈ Gamma N := by
    rw [Gamma_mem]
    simp [a, j, Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow, mul_apply,
      Fin.sum_univ_two, h₀, h₁, hdet]
  have ha' : g⁻¹ * a * g ∈ Gamma N := by simpa using (Gamma_normal N).conj_mem a ha g⁻¹
  have hd := Gamma_le_Gamma1 N ha'
  let d : Gamma0 N := ⟨_, Gamma1_in_Gamma0 N hd⟩
  have hπ : (Gamma0Map N).toHomUnits d = 1 := (mem_Gamma1_iff_toHomUnits_eq_one d).mp hd
  have he : ModularGroup.T ^ j * g * d = h := by
    change _ * _ * (g⁻¹ * (ModularGroup.T ^ (-j) * (h * g⁻¹)) * g) = h
    group
  simpa only [he, map_inv, cuspCharacter, MonoidHom.comp_apply, hπ, map_one,
    inv_one, Units.val_one, one_mul] using (hB j g d).symm

/-- Interpolate at principal level before imposing the diamond transformation rule. -/
private theorem exists_primitive_boundary {B : SL(2, ℤ) → ℂ} (hB : IsBoundaryData χ B)
    (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
    ∃ f ∈ primitiveEisensteinSubspace N hk,
      ∀ g : SL(2, ℤ), constantTermAt g f = B g⁻¹ := by
  classical
  let c (a : Fin 2 → ZMod N) := if h : ∃ g, bottomRow N g = a then B h.choose / 2 else 0
  have hc (g : SL(2, ℤ)) : c (bottomRow N g) = B g / 2 := by
    have h : ∃ δ, bottomRow N δ = bottomRow N g := ⟨g, rfl⟩
    simp only [c, dite_eq_left h, boundary_eq_of_bottomRow hB h.choose_spec]
  let neg : Gamma0 N := ⟨-1, neg_one_mem_Gamma0 N⟩
  have hn : neg⁻¹ = neg := Subtype.ext (by simp [neg])
  have hb (g : SL(2, ℤ)) : B (-g) = (-1 : ℂ) ^ k * B g := by
    have h := hB 0 g neg
    rw [hn] at h
    simpa [neg, cuspCharacter, Gamma0Map_apply, hp] using h
  have hr (g : SL(2, ℤ)) : (![0, -1] : Fin 2 → ZMod N) ᵥ* (g : SL(2, ZMod N)) =
      bottomRow N (-g) := by
    ext i
    simp [bottomRow_apply, vecMul, dotProduct, Fin.sum_univ_two]
  refine ⟨∑ a, c a • eisensteinSeriesMF hk a,
    (mem_primitiveEisensteinSubspace_iff hk _).mpr ⟨c, rfl⟩, fun g ↦ ?_⟩
  simp only [map_sum, map_smul, constantTermAt_eisensteinSeriesMF, vecMul_eq_iff_eq_vecMul_inv,
    ← map_inv, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr, hc, hb]
  change B g⁻¹ / 2 + ((-1 : ℂ) ^ k * B g⁻¹ / 2) * (-1) ^ k = B g⁻¹
  have hs : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
    rw [← mul_zpow, neg_one_mul, neg_neg, _root_.one_zpow]
  linear_combination B g⁻¹ / 2 * hs

/-- Every covariant boundary function occurs as the constant terms of a modular
form of the prescribed weight and character. -/
theorem exists_modForm_of_boundaryData {B : SL(2, ℤ) → ℂ} (hB : IsBoundaryData χ B)
    (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
    ∃ f : modFormCharSpace k χ.toUnitHom, boundaryValues f = B := by
  classical
  obtain ⟨f, hf, hF⟩ := exists_primitive_boundary hB hk hp
  have hslash (d : Gamma0 N) :
      ⇑f ∣[k] mapGL ℝ (d : SL(2, ℤ)) = (cuspCharacter χ d : ℂ) • ⇑f := by
    let A := (ModularForm.restrictₗ _ ℂ (Gamma_map_inv_conjAct_eq N (d : SL(2, ℤ))).ge).comp
      (ModularForm.translateₗ (k := k) (mapGL ℝ (d : SL(2, ℤ))) (by simp))
    let b : ℂ := cuspCharacter χ d
    have hco : ⇑(A f) = ⇑f ∣[k] mapGL ℝ (d : SL(2, ℤ)) := by
      simp only [A, LinearMap.comp_apply, restrictₗ_apply, coe_restrict, translateₗ_apply,
        coe_translate]
    have hA : A f ∈ primitiveEisensteinSubspace N hk := by
      obtain ⟨c, rfl⟩ := (mem_primitiveEisensteinSubspace_iff hk f).mp hf
      simp only [map_sum, map_smul, A, translateₗ_eisensteinSeriesMF]
      exact Submodule.sum_mem _ fun a _ ↦
        Submodule.smul_mem _ _ (mem_primitiveEisensteinSubspace hk _)
    have he := (primitiveEisensteinSubspace N hk).sub_mem hA
      ((primitiveEisensteinSubspace N hk).smul_mem b hf)
    have hs : A f - b • f ∈ cuspFormSubmodule _ k := by
      apply (mem_cuspFormSubmodule_iff_constantTermAt_eq_zero _).mpr
      intro γ
      have ht : constantTermAt γ (A f) = constantTermAt ((d : SL(2, ℤ)) * γ) f := by
        simp only [constantTermAt_eq_valueAtInfty, coe_translate, hco, map_mul,
          SlashAction.slash_mul]
      simp only [map_sub, map_smul, ht, hF, _root_.mul_inv_rev, smul_eq_mul, sub_eq_zero]
      simpa only [zpow_zero, one_mul, Subgroup.coe_inv, inv_inv] using hB 0 γ⁻¹ d⁻¹
    have hz := Submodule.disjoint_def.mp (disjoint_primitiveEisensteinSubspace_cuspFormSubmodule hk)
      _ he hs
    exact hco.symm.trans (congrArg DFunLike.coe (sub_eq_zero.mp hz))
  let F : ModularForm (Gamma1 N) k := ModularForm.ofSlashInvariant
    Subgroup.IsArithmetic.isCusp_of_isCusp f (by
      rintro _ ⟨g, hg, rfl⟩
      let d : Gamma0 N := ⟨g, Gamma1_in_Gamma0 N hg⟩
      have hd := (mem_Gamma1_iff_toHomUnits_eq_one d).mp hg
      simpa only [cuspCharacter, MonoidHom.comp_apply, hd, map_one, Units.val_one, one_smul]
        using hslash d)
  have hcoe : ⇑F = ⇑f := ModularForm.coe_ofSlashInvariant ..
  have hmem : F ∈ modFormCharSpace k χ.toUnitHom := by
    rw [mem_modFormCharSpace_iff_nebentypus, hcoe]
    exact hslash
  refine ⟨⟨F, hmem⟩, funext fun g ↦ ?_⟩
  have h : boundaryValues (⟨F, hmem⟩ : modFormCharSpace k χ.toUnitHom) g =
      constantTermAt g⁻¹ f := by
    change constantTermAt g⁻¹ F = constantTermAt g⁻¹ f
    simp only [constantTermAt_eq_valueAtInfty, coe_translate, hcoe]
  rw [h, hF, inv_inv]

theorem singularConstantTerms_surjective (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
    Function.Surjective (singularConstantTerms k χ) := by
  intro v
  obtain ⟨B, hB, hv⟩ := exists_boundaryData v
  obtain ⟨f, hf⟩ := exists_modForm_of_boundaryData hB hk hp
  exact ⟨f, funext fun c ↦ (congrFun hf c.val.out.out).trans (hv c)⟩

/-- In every compatible weight at least three the codimension of the cusp forms
in the analytic modular-form character space is the conductor-restricted cusp sum. -/
theorem finrank_modFormCharSpace_eq_cusp_add (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ) ^ k) :
    Module.finrank ℂ (modFormCharSpace k χ.toUnitHom) =
      Module.finrank ℂ (cuspFormsWithCharacter k χ) + cuspTerm K.contains := by
  classical
  let C := {c // admissibleOrbit χ c}
  let : Fintype C := Fintype.ofFinite _
  have h := (singularConstantTerms k χ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (singularConstantTerms_surjective hk hp), finrank_top,
    ker_singularConstantTerms, LinearMap.finrank_range_of_inj
      (cuspToModFormCharSpace_injective _ _)] at h
  have hc : Fintype.card C = cuspTerm K.contains :=
    Nat.card_eq_fintype_card.symm.trans (singularCycleCount_T K)
  change Module.finrank ℂ (C → ℂ) + _ = _ at h
  rw [Module.finrank_pi, hc] at h
  exact h.symm.trans (Nat.add_comm _ _)

/-- Conductor form of the codimension formula, for a character given directly. -/
theorem finrank_modFormCharSpace_eq_cusp_add_conductor (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ) ^ k) :
    Module.finrank ℂ (modFormCharSpace k χ.toUnitHom) =
      Module.finrank ℂ (cuspFormsWithCharacter k χ) +
        ∑ d ∈ N.divisors, if d.gcd (N / d) ∣ N / χ.conductor then
          (d.gcd (N / d)).totient else 0 := by
  rw [finrank_modFormCharSpace_eq_cusp_add (CharacterKernel.ofCharacter χ) hk hp, cuspTerm_eq]

end WeightTwoCusps.CharacterDimension
