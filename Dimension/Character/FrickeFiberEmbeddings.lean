module

public import Dimension.Character.FrickeCuspCount

/-! # Fricke embeddings and congruence cosets -/

@[expose] public noncomputable section

open AlgebraicCurve ModularCurve.LevelN CongruenceSubgroup
open scoped MatrixGroups IntermediateField Pointwise
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure
open P2MW.S_ModularCurve_LevelN_twelve_mul_add_mul_index_le_genusFF.ModularCurve.LevelN.GenusBound
open P2MW.S_AlgebraicCurve_Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.P2MKcA.HilbertB

namespace WeightTwoCusps.CharacterDimension

variable (N : ℕ) [NeZero N] (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ring N) E]
  [IsScalarTower ℂ (ring N) E] [IsFractionRing (ring N) E]

local notation "L" => gamma0FrickeField N E
local notation "H" => MonoidHom.range (MonoidHom.comp (σHom N E) (Subgroup.subtype (Gamma0 N)))
attribute [local instance] gamma0FrickeField_finiteDimensional

def frickeEmbeddingAt (g : SL(2, ℤ)) : L →ₐ[ℂ] E := (σHom N E g).toAlgHom.comp (gamma0FrickeField N E).val

private theorem deck_mem_image_iff (g : SL(2, ℤ)) :
    σHom N E g ∈ H ↔ g ∈ Gamma0 N := by
  constructor
  · rintro ⟨a,ha⟩
    have hk : g * a.val⁻¹ ∈ (σHom N E).ker := by
      change σHom N E (g * a.val⁻¹) = 1
      rw [map_mul, map_inv, ← show σHom N E a.val = σHom N E g from ha, mul_inv_cancel]
    rw [ker_σHom_eq] at hk
    have h0 := Gamma0_mem.mpr (entry_10_eq_zero_of_mem_Gpm N hk)
    simpa using (Gamma0 N).mul_mem h0 a.property
  · intro h
    exact ⟨⟨g,h⟩,rfl⟩

theorem frickeEmbeddingAt_eq_iff (g h : SL(2, ℤ)) :
    frickeEmbeddingAt N E g = frickeEmbeddingAt N E h ↔ (g : SL(2, ℤ) ⧸ Gamma0 N) = h := by
  rw [QuotientGroup.eq, ← deck_mem_image_iff N E]
  constructor
  · intro heq
    let s := σHom N E (g⁻¹ * h)
    have hfix (x : E) (hx : x ∈ L) : s x = x := by
      change σHom N E (g⁻¹ * h) x = x
      rw [map_mul, map_inv]
      change (σHom N E g).symm (σHom N E h x) = x
      have he := DFunLike.congr_fun heq (⟨x,hx⟩ : L)
      change σHom N E g x = σHom N E h x at he
      rw [← he, AlgEquiv.symm_apply_apply]
    let a := liftE L s hfix
    have hr := finite_range N E
    have : Finite H := Finite.of_injective (Subgroup.inclusion (show H ≤ (σHom N E).range from
      by rintro _ ⟨d,rfl⟩; exact ⟨d.val,rfl⟩)) (Subgroup.inclusion_injective _)
    obtain ⟨u,hu⟩ := FixedPoints.toAlgAut_surjective H E a
    have hu' : u.val = s := AlgEquiv.ext fun x ↦ DFunLike.congr_fun hu x
    change s ∈ H
    rw [← hu']
    exact u.property
  · intro hs
    ext x
    have he := (IntermediateField.mem_fixedField_iff H x.val).mp x.property _ hs
    rw [map_mul, map_inv] at he
    change (σHom N E g).symm (σHom N E h x.val) = x.val at he
    exact ((σHom N E g).symm_apply_eq.mp he).symm

variable (x : gamma0FrickeField N E)
variable (hx : IntermediateField.fixedField (σHom N E).range = ℂ⟮(x : E)⟯)

include hx in
theorem frickeEmbeddingAt_surjective (f : L →ₐ[ℂ] E) (hf : f x = x.val) :
    ∃ g, frickeEmbeddingAt N E g = f := by
  let _ : IsGalois ℂ⟮(x : E)⟯ E := hx ▸ isGalois_fixedField N E
  obtain ⟨s,hs⟩ := exists_algEquiv_comp_eq x x.val (gamma0FrickeField N E).val f rfl hf
  obtain ⟨g,hg⟩ := fricke_deck_surjective N E _ hx s
  refine ⟨g, AlgHom.ext fun a ↦ ?_⟩
  change σHom N E g a.val = _
  rw [hg]
  exact hs a

def frickeCosetEmbeddingEquiv :
    (SL(2, ℤ) ⧸ Gamma0 N) ≃ {f : L →ₐ[ℂ] E // f x = x.val} := by
  let f (g : SL(2, ℤ)) : {f : L →ₐ[ℂ] E // f x = x.val} := ⟨frickeEmbeddingAt N E g,
    (IntermediateField.mem_fixedField_iff (σHom N E).range x.val).mp
      (hx.symm ▸ IntermediateField.mem_adjoin_simple_self ℂ x.val) _ ⟨g,rfl⟩⟩
  let e : (SL(2, ℤ) ⧸ Gamma0 N) → {f : L →ₐ[ℂ] E // f x = x.val} :=
    Quotient.lift f (fun g h he ↦ Subtype.ext ((frickeEmbeddingAt_eq_iff N E g h).mpr (Quotient.sound he)))
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · intro a b
    induction a using Quotient.inductionOn with | h a =>
      induction b using Quotient.inductionOn with | h b =>
        intro hh
        exact (frickeEmbeddingAt_eq_iff N E a b).mp (congrArg Subtype.val hh)
  · intro v
    obtain ⟨g, hg⟩ := frickeEmbeddingAt_surjective N E x hx v.val v.property
    exact ⟨(g : SL(2, ℤ) ⧸ Gamma0 N), Subtype.ext hg⟩

theorem frickeCosetEmbeddingEquiv_mk (g : SL(2, ℤ)) :
    (frickeCosetEmbeddingEquiv N E x hx (g : SL(2, ℤ) ⧸ Gamma0 N)).val = frickeEmbeddingAt N E g := rfl

end WeightTwoCusps.CharacterDimension

