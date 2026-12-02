/-
Adapted from ModularCurve.isIntegral_and_isIntegral_of_mem_riemannRochSpace_weightFloor,
anthropics/fermats-last-theorem, revision 6e837e75355538c7f80bab5b956861e86c4eacc2.
Copyright (c) 2026 Anthropic, PBC. Released under the Apache 2.0 license.
See Dimension/FLT/LICENSE and Dimension/FLT/NOTICE.
-/
module

public import Dimension.Character.LowerBoundDivisor
public import Dimension.Character.LowerBoundPlaces
public import TauCeti.FieldTheory.FunctionField.HolomorphyRing.Basic
import Mathlib.Tactic

/-! # Integral coordinates for even-weight sections

Stichtenoth's affine integral-closure theorem, formalized in TauCeti, identifies
integrality over `K[j]` with regularity where `j` is regular. Applying it in the
two charts `j` and `1/j` gives the polynomial relations used to lift sections.
-/

@[expose] public noncomputable section

open AlgebraicCurve

namespace WeightTwoCusps.CharacterDimension

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem mem_place_iff_ord_nonneg (v : Place K F) (f : F) :
    f ∈ v.toValuationSubring ↔ 0 ≤ v.ord f := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp [v.ord_zero]
  · rw [v.mem_iff_adicValuation_le_one, Place.ord, neg_nonneg,
      WithZero.log_le_iff_le_exp (v.adicValuation_ne_zero hf), WithZero.exp_zero]

/-- Integrality over an affine coordinate follows by testing the normalized
orders at the places in that affine chart. -/
theorem isIntegral_adjoin_of_orders (hF : TauCeti.IsFunctionField K F) (j z : F)
    (h : ∀ v : Place K F, 0 ≤ v.ord j → 0 ≤ v.ord z) :
    IsIntegral (Algebra.adjoin K ({j} : Set F)) z := by
  change z ∈ (integralClosure (Algebra.adjoin K ({j} : Set F)) F).restrictScalars K
  rw [TauCeti.restrictScalars_integralClosure_eq_holomorphyRing hF,
    TauCeti.mem_holomorphyRing_iff]
  intro p hp
  have hj := hp (Algebra.self_mem_adjoin_singleton K j)
  let v := toDivisorPlace p
  exact (mem_place_iff_ord_nonneg v z).mpr (h v ((mem_place_iff_ord_nonneg v j).mp hj))

private theorem ord_pow_nat (v : Place K F) (f : F) (n : ℕ) :
    v.ord (f ^ n) = n * v.ord f := by
  rw [← zpow_natCast, Place.ord_zpow]

/-- The two integral expressions defining the even-weight holomorphic lift
over the affine charts of the j-line. -/
theorem integral_coordinates_of_weightFloor_section [HasPrincipalDivisors K F]
    (hF : TauCeti.IsFunctionField K F) (j : F) (hj : j ≠ 0) (hc : j - 1728 ≠ 0)
    (m : ℕ) (G : F) (hG : G ∈ LSpace (weightFloorDivisor (K := K) j hj hc m)) :
    IsIntegral (Algebra.adjoin K ({j} : Set F)) (G ^ 6 * j ^ (4 * m) * (j - 1728) ^ (3 * m)) ∧
      IsIntegral (Algebra.adjoin K ({j⁻¹} : Set F)) (G ^ 2 * j ^ m * (j - 1728) ^ m) := by
  rcases eq_or_ne G 0 with rfl | hG0
  · simp
    exact ⟨isIntegral_zero, isIntegral_zero⟩
  have hlocal (v : Place K F) := ((mem_riemannRochSpace_iff.mp hG v).resolve_left hG0)
  constructor
  · apply isIntegral_adjoin_of_orders hF
    intro v hv
    have hcpos : 0 ≤ v.ord (j - 1728) := by
      apply (mem_place_iff_ord_nonneg _ _).mp
      apply v.toValuationSubring.sub_mem ((mem_place_iff_ord_nonneg _ _).mpr hv)
      change (1728 : F) ∈ v.toValuationSubring
      simpa only [map_ofNat] using v.algebraMap_mem' (1728 : K)
    have h := hlocal v
    rw [weightFloorDivisor_apply] at h
    rw [v.ord_mul (mul_ne_zero (pow_ne_zero _ hG0) (pow_ne_zero _ hj)) (pow_ne_zero _ hc),
      v.ord_mul (pow_ne_zero _ hG0) (pow_ne_zero _ hj)]
    simp only [ord_pow_nat, Nat.cast_mul, Nat.cast_ofNat]
    have h3 := Int.ediv_mul_le (2 * (m : ℤ) * v.ord j) (by decide : (3 : ℤ) ≠ 0)
    have h2 := Int.ediv_mul_le ((m : ℤ) * v.ord (j - 1728)) (by decide : (2 : ℤ) ≠ 0)
    by_cases h₁ : 0 < v.ord j <;> by_cases h₂ : 0 < v.ord (j - 1728)
    · simp only [ite_eq_left h₁, ite_eq_left h₂] at h
      nlinarith
    · have hz : v.ord (j - 1728) = 0 := by omega
      simp only [ite_eq_left h₁, ite_eq_right h₂, add_zero] at h
      rw [hz]
      nlinarith
    · have hz : v.ord j = 0 := by omega
      rw [ite_eq_right h₁, ite_eq_left h₂, hz, mul_zero, zero_add] at h
      rw [hz]
      nlinarith
    · have hz : v.ord j = 0 := by omega
      have hz' : v.ord (j - 1728) = 0 := by omega
      rw [ite_eq_right h₁, ite_eq_right h₂, hz, mul_zero, add_zero, neg_zero] at h
      rw [hz, hz']
      nlinarith
  · apply isIntegral_adjoin_of_orders hF
    intro v hv
    rw [Place.ord_inv] at hv
    have h := hlocal v
    rw [weightFloorDivisor_apply] at h
    rw [v.ord_mul (mul_ne_zero (pow_ne_zero _ hG0) (pow_ne_zero _ hj)) (pow_ne_zero _ hc),
      v.ord_mul (pow_ne_zero _ hG0) (pow_ne_zero _ hj)]
    simp only [ord_pow_nat, Nat.cast_ofNat]
    by_cases hn : v.ord j < 0
    · have hp := ord_sub_const_of_neg v hj (1728 : K) hn
      simp only [map_ofNat] at hp
      simp only [ite_eq_right (by omega : ¬ 0 < v.ord j), hp, add_zero] at h
      rw [hp]
      nlinarith
    · have hz : v.ord j = 0 := by omega
      have hpos : 0 ≤ v.ord (j - 1728) := by
        apply (mem_place_iff_ord_nonneg _ _).mp
        apply v.toValuationSubring.sub_mem ((mem_place_iff_ord_nonneg _ _).mpr hz.ge)
        change (1728 : F) ∈ v.toValuationSubring
        simpa only [map_ofNat] using v.algebraMap_mem' (1728 : K)
      simp only [hz, lt_irrefl, ite_false, mul_zero, zero_add] at h ⊢
      by_cases hp : 0 < v.ord (j - 1728)
      · rw [ite_eq_left hp] at h
        nlinarith [Int.ediv_mul_le ((m : ℤ) * v.ord (j - 1728)) (by decide : (2 : ℤ) ≠ 0)]
      · have hz' : v.ord (j - 1728) = 0 := by omega
        simp only [ite_eq_right hp, neg_zero] at h
        rw [hz']
        nlinarith

private theorem isIntegral_map_coordinate {L : Type*} [Field L] [Algebra K L] (ι : F →ₐ[K] L)
    (j z : F) (hz : IsIntegral (Algebra.adjoin K ({j} : Set F)) z) :
    IsIntegral (Algebra.adjoin K ({ι j} : Set L)) (ι z) := by
  let A := Algebra.adjoin K ({j} : Set F)
  have h : IsIntegral (A.map ι) (ι z) := IsIntegral.map_of_comp_eq
    (A.equivMapOfInjective ι ι.injective).toRingEquiv.toRingHom ι.toRingHom
    (by ext; rfl) hz
  have he : A.map ι = Algebra.adjoin K ({ι j} : Set L) := by
    dsimp only [A]
    rw [← Algebra.adjoin_image, Set.image_singleton]
  rwa [he] at h

/-- The integral section equations persist in particular in the Laurent expansion field. -/
theorem integral_coordinates_of_weightFloor_section_map [HasPrincipalDivisors K F]
    {L : Type*} [Field L] [Algebra K L] (ι : F →ₐ[K] L) (hF : TauCeti.IsFunctionField K F)
    (j : F) (hj : j ≠ 0) (hc : j - 1728 ≠ 0) (m : ℕ) (G : F)
    (hG : G ∈ LSpace (weightFloorDivisor (K := K) j hj hc m)) :
    IsIntegral (Algebra.adjoin K ({ι j} : Set L))
        ((ι G) ^ 6 * (ι j) ^ (4 * m) * (ι j - 1728) ^ (3 * m)) ∧
      IsIntegral (Algebra.adjoin K ({(ι j)⁻¹} : Set L))
        ((ι G) ^ 2 * (ι j) ^ m * (ι j - 1728) ^ m) := by
  obtain ⟨h₁, h₂⟩ := integral_coordinates_of_weightFloor_section hF j hj hc m G hG
  have h₂' := isIntegral_map_coordinate ι j⁻¹ _ h₂
  rw [map_inv₀] at h₂'
  simpa only [map_mul, map_pow, map_sub, map_ofNat] using
    And.intro (isIntegral_map_coordinate ι j _ h₁) h₂'

end WeightTwoCusps.CharacterDimension
