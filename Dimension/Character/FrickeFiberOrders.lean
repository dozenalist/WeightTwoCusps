module

public import Dimension.Character.FrickeFiberEmbeddings
import Mathlib.Tactic

/-! # Local degrees as lengths of cycles on Γ₀ cosets -/

@[expose] public noncomputable section
open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup
open scoped MatrixGroups IntermediateField Pointwise
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_AlgebraicCurve_Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.P2MKcA.HilbertB

namespace WeightTwoCusps.CharacterDimension
variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]
local notation "L" => gamma0FrickeField N E
local notation "act" => frickeDeck N E
attribute [local instance] gamma0FrickeField_finiteDimensional

theorem fricke_restrictAlong_embeddingAt (g : SL(2,ℤ))
    (hi : (frickeEmbeddingAt N E g).toRingHom.IsIntegral) (W : Place ℂ E) :
    W.restrictAlong (frickeEmbeddingAt N E g) hi = (act g⁻¹ • W).restrict L := by
  apply Place.ext
  ext z
  change frickeEmbeddingAt N E g z ∈ W.toValuationSubring ↔ (z : E) ∈ (act g⁻¹ • W).toValuationSubring
  rw [SemilinearAut.smul_toValuationSubring, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
    ← map_inv, inv_inv]
  rfl

/-- The normalized order at an intermediate place is the number of embeddings
in its fiber. Under the Γ₀ coset equivalence this is the cardinal of the
orbit of the generator of the full stabilizer. -/
theorem fricke_fiber_order_eq_cycle (x : L)
    (hx : IntermediateField.fixedField (σHom N E).range = ℂ⟮(x : E)⟯)
    (c : ℂ) (W : Place ℂ E) (hw : 0 < W.ord ((x : E) - algebraMap ℂ E c))
    (d : SL(2, ℤ)) (hs : ∀ y : SL(2,ℤ), act y • W = W ↔ σHom N E y ∈ Subgroup.zpowers (σHom N E d))
    (g : SL(2,ℤ)) :
    ((act g⁻¹ • W).restrict L).ord (x - algebraMap ℂ L c) =
      Nat.card (MulAction.orbit (Subgroup.zpowers d) (g : SL(2,ℤ) ⧸ Gamma0 N)) := by
  let _ : FiniteDimensional ℂ⟮(x : E)⟯ E := hx ▸ finiteDimensional_fixedField N E
  let _ : IsGalois ℂ⟮(x : E)⟯ E := hx ▸ isGalois_fixedField N E
  let e := frickeCosetEmbeddingEquiv N E x hx
  let f := e (g : SL(2,ℤ) ⧸ Gamma0 N)
  have hint (ψ : L →ₐ[ℂ] E) (hψ : ψ x = x.val) : ψ.toRingHom.IsIntegral := by
    obtain ⟨u,rfl⟩ := frickeEmbeddingAt_surjective N E x hx ψ hψ
    have hi : (algebraMap L E).IsIntegral := fun y ↦ IsIntegral.of_finite L y
    exact RingHom.IsIntegral.trans _ _ hi
      (RingHom.isIntegral_of_surjective _ (σHom N E u).surjective)
  have h := (Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois ℂ x x.val c
    (gamma0FrickeField N E).val rfl inferInstance inferInstance hint W hw).2.2.2.2 f.val f.property
  have eqg : W.restrictAlong f.val (hint f.val f.property) = (act g⁻¹ • W).restrict L :=
    fricke_restrictAlong_embeddingAt N E _ _ _
  rw [eqg] at h
  rw [h]
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply Nat.card_congr
  symm
  apply e.subtypeEquiv
  intro b
  induction b using Quotient.inductionOn with | h b =>
    change (b : SL(2,ℤ) ⧸ Gamma0 N) ∈ MulAction.orbit (Subgroup.zpowers d) _ ↔
      W.restrictAlong (frickeEmbeddingAt N E b) _ = _
    rw [fricke_restrictAlong_embeddingAt, gamma0Fricke_orbit_eq_iff N E W d hs]
    rw [Quotient.eq, MulAction.orbitRel_apply]

end WeightTwoCusps.CharacterDimension
