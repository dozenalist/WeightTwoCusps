module

public import Dimension.Character.FrickeFiberOrders
public import Dimension.Character.Parabolic
public import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

/-! # Normalized pole orders and cusp remainders -/

@[expose] public noncomputable section
open AlgebraicCurve CongruenceSubgroup ModularCurve.LevelN ModularGroup
open scoped MatrixGroups IntermediateField Pointwise ModularForm
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound (adjoin_inv_eq)
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_neg_forall_smul_eq.ModularCurve.LevelN.CuspPlaces

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "L" => gamma0FrickeField N E
local notation "J" => gamma0FrickeJ N E
local notation "P" => cuspPlace N E
local notation "act" => frickeDeck N E
local notation "n" => Fintype.card (ZMod N)ˣ
attribute [local instance] gamma0FrickeField_finiteDimensional

/-- The T-cycle on the coset of γ⁻¹ has the width of γ∞. -/
theorem card_gamma0_translation_orbit (γ : SL(2,ℤ)) :
    Nat.card (MulAction.orbit (Subgroup.zpowers T) ((γ⁻¹ : SL(2,ℤ)) : SL(2,ℤ) ⧸ Gamma0 N)) =
      N / Nat.gcd N ((γ 1 0).natAbs^2) := by
  classical
  let b := ((γ⁻¹ : SL(2,ℤ)) : SL(2,ℤ) ⧸ Gamma0 N)
  change Nat.card (MulAction.orbit (Subgroup.zpowers T) b) = _
  let := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers T) b)
  rw [Nat.card_eq_fintype_card, ← MulAction.minimalPeriod_eq_card]
  have hd (m : ℕ) : Function.minimalPeriod (T • ·) b ∣ m ↔
      N / Nat.gcd N ((γ 1 0).natAbs^2) ∣ m := by
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
    change ((T ^ m * γ⁻¹ : SL(2,ℤ)) : SL(2,ℤ) ⧸ Gamma0 N) = γ⁻¹ ↔ _
    rw [eq_comm, QuotientGroup.eq]
    simpa only [inv_inv, ← mul_assoc, zpow_natCast, Int.natCast_dvd_natCast] using
      TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ (m : ℤ)
  exact Nat.dvd_antisymm ((hd _).mpr dvd_rfl) ((hd _).mp dvd_rfl)

/-- At the place associated to γ∞ the pole order of j is the cusp width. -/
theorem gamma0Fricke_cusp_pole_order_width (γ : SL(2,ℤ)) :
    -(gamma0FrickeCuspAt N E γ⁻¹).ord J = (N / Nat.gcd N ((γ 1 0).natAbs^2) : ℕ) := by
  have hcoord : IntermediateField.fixedField (σHom N E).range = ℂ⟮((J⁻¹ : L) : E)⟯ :=
    (fixedField_eq N E).trans (adjoin_inv_eq _).symm
  have hpos : 0 < (P).ord (((J⁻¹ : L) : E) - algebraMap ℂ E 0) := by
    change 0 < (P).ord ((jK N E)⁻¹ - _)
    simpa only [map_zero, sub_zero, Place.ord_inv, neg_pos] using ord_jK_neg N E
  have h := fricke_fiber_order_eq_cycle N E J⁻¹ hcoord 0 P hpos T
    (fricke_fullCusp_inertia_of_bound N E (fricke_cusp_pole_bound N E)).2 γ⁻¹
  rw [map_zero, sub_zero, Place.ord_inv, card_gamma0_translation_orbit] at h
  exact h

/-- The exact downstairs order at a cusp in its width-N Fourier coordinate. -/
theorem gamma0Fricke_cusp_character_order {k : ℕ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace (k : ℤ) χ.toUnitHom) (hA : A ≠ 0) (γ : SL(2,ℤ)) :
    let v := gamma0FrickeCuspAt N E γ⁻¹
    (N : ℤ) * (v.ord (frickeCharacterPower E A) - ((k*n : ℕ) : ℤ)*v.ord J) =
      ((N / Nat.gcd N ((γ 1 0).natAbs^2) : ℕ) : ℤ) * (12*n : ℕ) *
        (ordB N (⇑A.val ∣[(k : ℤ)] γ) : ℤ) := by
  dsimp only
  let W := act γ • P
  have hw := gamma0Fricke_cusp_pole_order_width N E γ
  simp only [gamma0FrickeCuspAt, inv_inv] at hw ⊢
  have h := frickeCharacterPower_cusp_order N E A hA γ
  change (N : ℤ) * (W.ord (algebraMap L E (frickeCharacterPower E A)) -
    ((k*n : ℕ) : ℤ)*W.ord (algebraMap L E J)) = - W.ord (algebraMap L E J) * _ * _ at h
  rw [W.ord_restrict (frickeCharacterPower E A), W.ord_restrict J] at h
  change (N : ℤ) * ((W.restrict L).ord _ - _ * (W.restrict L).ord _) = _
  rw [← hw]
  have he : (W.ramificationIndex L : ℤ) ≠ 0 := by exact_mod_cast (W.ramificationIndex_pos (F := L)).ne'
  apply mul_left_cancel₀ he
  linear_combination h

end WeightTwoCusps.CharacterDimension
