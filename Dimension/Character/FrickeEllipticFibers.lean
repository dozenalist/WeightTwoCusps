module

public import Dimension.Character.FrickeCuspCount
public import Dimension.Character.FrickeEllipticInertia
public import Dimension.Gamma_0.EllipticOrbits

/-! # Algebraic fibres above the two elliptic values on X₀(N) -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups Pointwise IntermediateField
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_exists_place_ord_sub_pos_forall_smul_eq.ModularCurve.LevelN.AnalyticPlaces
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "act" => frickeDeck N E
attribute [local instance] gamma0FrickeField_finiteDimensional

/-- Over the algebraically closed constant field a place has residue degree one.
Its ramification index over the fixed field is the order of its deck stabilizer. -/
theorem gamma0Fricke_ramificationIndex_eq_card_stabilizer (W : Place ℂ E) :
    W.ramificationIndex L =
      Nat.card {s : E ≃ₐ[L] E // SemilinearAut.ofAlgAut (s.restrictScalars ℂ) • W = W} := by
  let H := ((σHom N E).comp (Gamma0 N).subtype).range
  let _ : Finite H := finite_gamma0Deck N E
  let _ : IsGalois L E := IsGalois.of_fixed_field E H
  let _ : FiniteDimensional ℂ⟮jK N E⟯ E := fixedField_eq N E ▸ finiteDimensional_fixedField N E
  have hdeg := Place.deg_eq_one_of_isAlgClosed W (Place.deg_ne_zero_of_finiteDimensional_adjoin
    (jK N E) (transcendental_jK N E) W)
  exact (P2MW.S_AlgebraicCurve_Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.P2MKcA.HilbertB.card_stabilizer_eq
    (E := L) W hdeg).symm

/-- Orbits of a full stabilizer parametrize the entire fibre over a finite value of j. -/
def gamma0Fricke_jFiberEquiv (c : ℂ) (W : Place ℂ E) (d : SL(2, ℤ))
    (hW : 0 < W.ord (jK N E - algebraMap ℂ E c))
    (hd : ∀ g : SL(2, ℤ), act g • W = W ↔ σHom N E g ∈ Subgroup.zpowers (σHom N E d)) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers d) (SL(2, ℤ) ⧸ Gamma0 N) ≃
      {v : Place ℂ L // 0 < v.ord (gamma0FrickeJ N E - algebraMap ℂ L c)} := by
  let x := gamma0FrickeJ N E - algebraMap ℂ L c
  have hx : algebraMap L E x = jK N E - algebraMap ℂ E c := by
    dsimp only [x]
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  apply gamma0Fricke_placeOrbitEquiv N E W d hd
  · intro g
    let V := act g⁻¹ • W
    have hf : act g⁻¹ • (jK N E - algebraMap ℂ E c) = jK N E - algebraMap ℂ E c := by
      change σHom N E g⁻¹ _ = _
      rw [map_sub, σHom_jK, AlgEquiv.commutes]
    have ho : 0 < V.ord (algebraMap L E x) := by
      rw [hx, ← hf]
      change 0 < (act g⁻¹ • W).ord (act g⁻¹ • _)
      rw [SemilinearAut.ord_smul]
      exact hW
    rw [V.ord_restrict] at ho
    exact pos_of_mul_pos_right ho (Int.natCast_nonneg _)
  · intro v hv
    let _ : CharZero L := IntermediateField.charZero _
    obtain ⟨V,hV⟩ := Place.exists_restrict_eq (M := E) v
    have hr := V.ord_restrict (F := L) x
    rw [hx, hV] at hr
    have hp : 0 < V.ord (jK N E - algebraMap ℂ E c) := by
      rw [hr]
      exact mul_pos (by exact_mod_cast V.ramificationIndex_pos (F := L)) hv
    obtain ⟨g,hg⟩ := exists_fricke_deck_of_common_zero N E (fixedField_eq N E) c W V hW hp
    exact ⟨g⁻¹, by rw [inv_inv, show act g • W = V from hg, hV]⟩

/-- Orbits of S on the Γ₀ cosets parametrize the fibre above 1728. -/
def gamma0Fricke_I_fiberEquiv (hN : 2 ≤ N) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.S) (SL(2, ℤ) ⧸ Gamma0 N) ≃
      {v : Place ℂ L // 0 < v.ord (gamma0FrickeJ N E - algebraMap ℂ L 1728)} :=
  gamma0Fricke_jFiberEquiv N E 1728 (analyticPlace N E I) ModularGroup.S
    (by rw [(fricke_I_inertia N E hN).1]; decide) (fricke_I_inertia N E hN).2

/-- Orbits of ST on the Γ₀ cosets parametrize the fibre above zero. -/
def gamma0Fricke_rho_fiberEquiv (hN : 2 ≤ N) :
    MulAction.orbitRel.Quotient (Subgroup.zpowers (ModularGroup.S * ModularGroup.T)) (SL(2, ℤ) ⧸ Gamma0 N) ≃
      {v : Place ℂ L // 0 < v.ord (gamma0FrickeJ N E)} := by
  simpa only [map_zero, sub_zero] using gamma0Fricke_jFiberEquiv N E 0 (analyticPlace N E rho)
    (ModularGroup.S * ModularGroup.T)
    (by rw [map_zero, sub_zero, (fricke_rho_inertia N E hN).1]; decide) (fricke_rho_inertia N E hN).2

/-- The distinct places above 1728 are counted by the index and the elliptic fixed cosets. -/
theorem two_mul_gamma0Fricke_I_fiberCard (hN : 2 ≤ N) :
    2 * Nat.card {v : Place ℂ L // 0 < v.ord (gamma0FrickeJ N E - algebraMap ℂ L 1728)} =
      (Gamma0 N).index + gamma0EllipticTwoCount N := by
  rw [← Nat.card_congr (gamma0Fricke_I_fiberEquiv N E hN)]
  exact two_mul_gamma0SOrbitCount N

/-- The corresponding count above zero uses the order-three elliptic points. -/
theorem three_mul_gamma0Fricke_rho_fiberCard (hN : 2 ≤ N) :
    3 * Nat.card {v : Place ℂ L // 0 < v.ord (gamma0FrickeJ N E)} =
      (Gamma0 N).index + 2 * gamma0EllipticThreeCount N := by
  rw [← Nat.card_congr (gamma0Fricke_rho_fiberEquiv N E hN)]
  exact three_mul_gamma0STOrbitCount N

end WeightTwoCusps.CharacterDimension

