module

public import Dimension.Character.CharacterSturm
public import TauCeti.NumberTheory.ModularForms.Norm.Cusps
import Mathlib.Tactic

/-! # Valence of a modular form with Dirichlet character

Raising a form to the order of the diamond group kills its character.
TauCeti's finite-index valence theorem then computes the total order, with
the fractional cusp orders measured in the cusp widths of Γ₀(N).
-/

@[expose] public noncomputable section

open UpperHalfPlane MulAction CongruenceSubgroup TauCeti TauCeti.ModularForm
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.CharacterDimension

/-- The weighted interior orders and the fractional cusp orders of any
nonzero character form sum to its weight times the Γ₀(N) index divided by 12. -/
theorem character_valence_formula {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}
    (f : modFormCharSpace k χ.toUnitHom) (hf : f ≠ 0) :
    (∑ᶠ o : orbitRel.Quotient (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) ℍ,
      2 * (orderOfVanishingAt f.val o.out : ℚ) / (cardStabilizerOnOrbit o : ℚ)) +
      ∑ c : CuspTranslationOrbit (Gamma0 N : Subgroup (GL (Fin 2) ℝ)),
        (orderAtCuspTranslationOrbit (powerToGamma0 f) c : ℚ) / (Fintype.card (ZMod N)ˣ : ℚ) =
      (k : ℚ) * (Gamma0 N).index / 12 := by
  classical
  let n := Fintype.card (ZMod N)ˣ
  have hn : (n : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := (ZMod N)ˣ)
  have hf' : ⇑f.val ≠ (0 : ℍ → ℂ) := fun h ↦ hf (Subtype.ext (DFunLike.coe_injective h))
  have hpow : ⇑(powerToGamma0 f) ≠ (0 : ℍ → ℂ) := by
    rw [coe_powerToGamma0]
    intro h
    apply hf'
    funext τ
    exact eq_zero_of_pow_eq_zero (congrFun h τ)
  let G : Subgroup (GL (Fin 2) ℝ) := Gamma0 N
  have hcard : Nat.card (𝒮ℒ ⧸ G.subgroupOf 𝒮ℒ) = (Gamma0 N).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  have hweight (o : orbitRel.Quotient G ℍ) :
      (n : ℚ) * (2 * (orderOfVanishingAt f.val o.out : ℚ) / (cardStabilizerOnOrbit o : ℚ)) =
        weightedOrderOfVanishingOnSubgroupOrbit (powerToGamma0 f) o := by
    have ho : orderOfVanishingOnSubgroupOrbit (powerToGamma0 f) o =
        orderOfVanishingAt (powerToGamma0 f) o.out := calc
      _ = orderOfVanishingOnSubgroupOrbit (powerToGamma0 f) (Quotient.mk'' o.out) :=
        congrArg _ (Quotient.out_eq o).symm
      _ = _ := orderOfVanishingOnSubgroupOrbit_mk _ _
    rw [weightedOrderOfVanishingOnSubgroupOrbit_def, ho, coe_powerToGamma0,
      orderOfVanishingAt_pow (f := (⇑f.val : ℍ → ℂ)) f.val.holo']
    dsimp only [n]
    push_cast
    ring
  have h := valence_formula_finiteIndex (powerToGamma0 f) hpow
  rw [hcard] at h
  have hcancel (x : ℚ) : (n : ℚ) * (x / n) = x := by field_simp [hn]
  apply mul_left_cancel₀ hn
  rw [mul_add, mul_finsum, Finset.mul_sum]
  change (∑ᶠ o : orbitRel.Quotient G ℍ, (n : ℚ) * _) +
    (∑ c : CuspTranslationOrbit G, (n : ℚ) * ((orderAtCuspTranslationOrbit (powerToGamma0 f) c : ℚ) / n)) = _
  simp only [hweight, hcancel]
  rw [h]
  dsimp only [n]
  push_cast
  ring

end WeightTwoCusps.CharacterDimension
