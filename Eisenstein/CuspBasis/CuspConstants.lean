module

public import Eisenstein.CuspProduct.Combination
public import Eisenstein.CuspBasis.RationalPrefix
public import Eisenstein.CuspBasis.SupportedBoundary
public meta import Eisenstein.CuspBasis.EvaluatePrefix

/-! # Cuspidality certificates from constants at denominator divisors

For dilations of conductor-one Eisenstein series the constant at a cusp depends
only on the gcd of its denominator with the level. Certify the entire product
sum by checking one rational identity per divisor, including the weight-two correction.
-/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup Matrix.SpecialLinearGroup TauCeti.EisensteinSeries
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.Eisenstein

open Tactic

/-- Bundled modularity, principal character and the rational function on denominator divisors. -/
def PrincipalBoundary (N : ℕ) [NeZero N] (w : ℤ) (F : ℍ → ℂ) (b : ℕ → ℚ) : Prop :=
  ∃ f : ModularForm (Gamma1 N) w, ⇑f = F ∧ f ∈ modFormCharSpace w 1 ∧
    ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ f = (b ((γ 1 0).natAbs.gcd N) : ℂ)

theorem PrincipalBoundary.toCharacterBoundary {N : ℕ} [NeZero N] {w : ℤ} {F : ℍ → ℂ}
    {b : ℕ → ℚ} (h : PrincipalBoundary N w F b) :
    CharacterBoundary N w 1 F (fun d _ ↦ (b d : ℂ)) := by
  obtain ⟨f, hf, hχ, hb⟩ := h
  have he : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
  exact ⟨⟨f, he ▸ hχ⟩, hf, hb⟩

local notation "unitChar" => (1 : DirichletCharacter ℂ 1)

theorem principalBoundaryHigh {N : ℕ} [NeZero N] (k t : ℕ+)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (he : Even (k : ℕ)) (ht : (t : ℕ) ∣ N) :
    PrincipalBoundary N (k : ℕ) (productFactor k unitChar unitChar t)
      (fun d ↦ ((d.gcd t : ℚ) / (t : ℕ)) ^ (k : ℕ) *
        (-(bernoulliTable ((k : ℕ) + 1))[(k : ℕ)]! / (2 * (k : ℕ)))) := by
  have hp : unitChar (-1) * unitChar (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    simp only [modOne_apply, one_mul, he.neg_one_pow]
  have hd : (t : ℕ) * (1 * 1) ∣ N := by simpa using ht
  let f := normalizedCharEisensteinSeriesMFRaise unitChar unitChar (t : ℕ) hk hd
  refine ⟨f, (productFactor_eq_raised k _ _ t hk hd hp
    DirichletCharacter.isPrimitive_one_level_one).symm, ?_, ?_⟩
  · have h := normalizedCharEisensteinSeriesMFRaise_mem_modFormCharSpace
      unitChar unitChar hk hd
    simpa [DirichletCharacter.changeLevel_one] using h
  · intro γ
    obtain ⟨δ, ha, hc⟩ := γ.exists_scaled_cusp_reduction (t := (t : ℕ))
    have transport := ModularForm.constantTermAt_levelRaise
      (normalizedCharEisensteinSeriesMF unitChar unitChar hk dvd_rfl)
      (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hd) γ δ ha hc
    have hfr : f = TauCeti.ModularForm.levelRaise (t : ℕ)
        (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hd)
        (normalizedCharEisensteinSeriesMF unitChar unitChar hk dvd_rfl) := by
      ext z
      simp [f, TauCeti.ModularForm.levelRaise_apply]
    rw [hfr]
    refine transport.trans ?_
    rw [constantTermAt_levelOne,
      qExpansion_normalized_coeff unitChar unitChar hk dvd_rfl hp
        DirichletCharacter.isPrimitive_one_level_one 0]
    have h1 : (k : ℕ) ≠ 1 := by omega
    simp [Int.gcd, Nat.gcd_assoc, Nat.gcd_eq_right ht, fourierCoeff, constantTerm, h1, eq_ratCast]
    simpa using bernoulli'_lookup (k : ℕ)

theorem principalBoundaryCorrected {N : ℕ} [NeZero N] (t : ℕ+) (ht : (t : ℕ) ∣ N) :
    PrincipalBoundary N 2 (productFactor 2 unitChar unitChar t)
      (fun d ↦ (-1 / 24 : ℚ) * (1 - (d.gcd t : ℚ)^2 / (t : ℕ))) := by
  let g := correctedE2AtGamma1 N (t : ℕ) ht
  refine ⟨(-1 / 24 : ℂ) • g, ?_, Submodule.smul_mem _ _ (correctedE2AtGamma1_mem_charSpace _ ht),
    fun γ ↦ ?_⟩
  · simp [g, productFactor, FunLike.coe_smul]
  · have h : ModularForm.constantTermAt γ g =
        ModularForm.constantTermAt γ (correctedE2 (t : ℕ)) := by
      simp only [ModularForm.constantTermAt_eq_valueAtInfty, ModularForm.coe_translate, g,
        coe_correctedE2AtGamma1]
    rw [map_smul, h, constantTermAt_correctedE2]
    simp [Int.gcd, Nat.gcd_assoc, Nat.gcd_eq_right ht]

theorem principalBoundaryProduct {N w : ℕ} [NeZero N] {k l : ℤ} {F G : ℍ → ℂ}
    {b c : ℕ → ℚ} (hw : k + l = w) (h : PrincipalBoundary N k F b)
    (h' : PrincipalBoundary N l G c) :
    PrincipalBoundary N w (productColumn w 1 F G) (fun d ↦ b d * c d) := by
  obtain ⟨f, rfl, hm, hb⟩ := h
  obtain ⟨g, rfl, hm', hc⟩ := h'
  rw [productColumn_one, ← hw]
  refine ⟨f.mul g, ModularForm.coe_mul .., ?_, fun γ ↦ ?_⟩
  · simpa using mul_mem_modFormCharSpace hm hm'
  · rw [constantTermAt_mul, hb, hc, Rat.cast_mul]

theorem principalBoundaryNil (N : ℕ) [NeZero N] (w : ℤ) :
    PrincipalBoundary N w (productCombination []) (fun _ ↦ 0) := by
  exact ⟨0, rfl, Submodule.zero_mem _, fun _ ↦ by rw [map_zero, Rat.cast_zero]⟩

theorem principalBoundaryCons {N : ℕ} [NeZero N] {w : ℤ} {F : ℍ → ℂ}
    {ts : List (ℂ × (ℍ → ℂ))} {b c : ℕ → ℚ} {s : ℂ} {a : ℚ}
    (hs : s = (a : ℂ)) (hf : PrincipalBoundary N w F b)
    (hrest : PrincipalBoundary N w (productCombination ts) c) :
    PrincipalBoundary N w (productCombination ((s,F) :: ts)) (fun d ↦ a * b d + c d) := by
  obtain ⟨f, rfl, hm, hb⟩ := hf
  obtain ⟨g, hg, hm', hc⟩ := hrest
  refine ⟨s • f + g, ?_, Submodule.add_mem _ (Submodule.smul_mem _ _ hm) hm', fun γ ↦ ?_⟩
  · change ⇑(s • f + g) = s • ⇑f + productCombination ts
    rw [FunLike.coe_add, FunLike.coe_smul, hg]
  · simp only [map_add, map_smul, smul_eq_mul, hs, hb, hc, Rat.cast_add, Rat.cast_mul]

theorem principalBoundaryMember {N : ℕ} [NeZero N] {w : ℤ} {F : ℍ → ℂ} {b : ℕ → ℚ}
    (h : PrincipalBoundary N w F b) (hc : ∀ d ∈ N.divisors, b d = 0) :
    ∃ f : cuspFormsWithCharacter w (1 : DirichletCharacter ℂ N), (f.val : ℍ → ℂ) = F := by
  obtain ⟨g, rfl, hm, hb⟩ := h
  have hcusp : ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ g = 0 := by
    intro γ
    rw [hb, hc _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right .., NeZero.ne N⟩), Rat.cast_zero]
  let f : CuspForm (Gamma1 N) w :=
    { g.toSlashInvariantForm with
      holo' := g.holo'
      zero_at_cusps' := (ModularForm.isCuspForm_iff g).mp
        ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero g).mpr hcusp) }
  refine ⟨⟨f, (coe_mem_modFormCharSpace_iff _ _ f).mp ?_⟩, rfl⟩
  have eqChar : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
  change g ∈ modFormCharSpace w (1 : DirichletCharacter ℂ N).toUnitHom
  rwa [eqChar]

end WeightTwoCusps.Eisenstein

end

public meta section

open Lean Elab Tactic Meta
namespace WeightTwoCusps.Eisenstein

elab "cusp_boundary_scalar" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← goal.getType).eq? | failure
  let .app _ q := rhs | failure
  let (a, proof) ← Tactic.readRationalScalar lhs
  unless ← isDefEq q (Mathlib.Meta.NormNum.mkRawRatLit a) do failure
  unless ← isDefEq (← inferType proof) (← goal.getType) do failure
  goal.assign proof
  replaceMainGoal []

macro "cusp_principal_factor" : tactic => `(tactic| first
  | exact principalBoundaryCorrected _ (by decide)
  | exact principalBoundaryHigh _ _ (by decide) (by decide) (by decide))

macro "cusp_principal_product" : tactic => `(tactic| (
  apply principalBoundaryProduct
  case h => cusp_principal_factor
  case h' => cusp_principal_factor
  case hw => decide))

/-- Certify ordinary products of conductor-one factors, including dilations
and corrected weight two, in the principal character space at any positive level. -/
macro "cusp_principal_member" : tactic => `(tactic| (
  apply principalBoundaryMember
  case h =>
    repeat' first
      | apply principalBoundaryCons
      | exact principalBoundaryNil _ _
      | cusp_boundary_scalar
      | cusp_principal_product
  case hc => decide +kernel
  done))

macro "cusp_supported_factor" : tactic => `(tactic| first
  | (apply PrincipalBoundary.toCharacterBoundary; cusp_principal_factor)
  | (apply characterBoundaryFactor
     all_goals first
       | assumption
       | decide +kernel
       | exact DirichletCharacter.isPrimitive_one_level_one
       | exact primitive_of_kernel (CharacterKernel.ofExponents _) (by decide +kernel)
       | (simp only [Tactic.modOne_apply, *] <;> norm_num <;> done)
       | (norm_num [Tactic.modOne_apply, characterOfExponents_apply_table, stdAddChar_two,
           List.getD, ZMod.val_natCast, ZMod.val_ofNat] <;> done)
     done))

/-- Keep each character factor's constant as a symbol on its denominator support.
This allows cancellation across GP product columns that share the same factor. -/
macro "cusp_supported_member" : tactic => `(tactic| (
  apply characterBoundaryMember
  case h =>
    repeat' first
      | apply characterBoundaryCons
      | exact characterBoundaryNil
      | (apply characterBoundaryProduct
         case hf => cusp_supported_factor
         case hg => cusp_supported_factor
         case hw => decide
         case hχ => eisenstein_product_character)
    done
  case hc =>
    intro d hd γ
    fin_cases hd <;>
      norm_num [AllowsDenominator, factorIndex, PNat.val_ofNat, Tactic.cyclotomicValue_singleton] <;>
      ring
    done))

/-- Certify the GP sum in its requested character space using its cusp constants. -/
macro "cusp_basis_member" : tactic => `(tactic| first
  | cusp_principal_member | cusp_disjoint_members | cusp_supported_member)

end WeightTwoCusps.Eisenstein
