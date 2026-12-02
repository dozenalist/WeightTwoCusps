module

public import Eisenstein.WeightOneBoundary
public import Eisenstein.TorsionWeightOneFourier
public import Eisenstein.FactorRealization
public import Eisenstein.WeightOneHecke

/-! # Explicit GP-normalized Eisenstein factors in every positive weight -/

@[expose] public noncomputable section

open UpperHalfPlane ZMod ModularForm Matrix.SpecialLinearGroup
open scoped Real MatrixGroups

namespace WeightTwoCusps.Eisenstein

private theorem weightOnePointExpansion (M : ℕ) [NeZero M] (a : Fin 2 → ZMod M) (n : ℕ) :
    (qExpansion M ((weightOneTorsionFamily M).form a)).coeff n =
      torsionWeightOneFourierCoeff M (a 0) (a 1) n := by
  simpa only [weightOneTorsionFamily, liftTorsion, Int.cast_natCast, ZMod.natCast_zmod_val] using
    torsionWeightOneMF_qExpansion_coeff M (liftTorsion a) n

variable {u v N : ℕ} [NeZero u] [NeZero v] [NeZero N]
variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

/-- The undilated character projection equals the explicit GP series, including its constant. -/
theorem weightOneFromTorsion_eq_productFactor (hψ : ψ ≠ 1) (hφ : φ.IsPrimitive)
    (hp : ψ (-1) * φ (-1) = -1) :
    ((weightOneFromTorsion ψ φ (weightOneTorsionFamily (u*v))).val : ℍ → ℂ) =
      productFactor 1 φ ψ 1 := by
  apply weightOneFromTorsion_coe ψ φ _ hψ hφ hp
  · intro a ha
    exact (weightOnePointExpansion (u*v) a 0).trans (by simp only [torsionWeightOneFourierCoeff, ha, ite_true, ite_false])
  · intro n hn a
    exact (weightOnePointExpansion (u*v) a n).trans (by simp only [torsionWeightOneFourierCoeff, hn, ite_false])

/-- Realize an admissible dilation using the nonprincipal first character. -/
def productFactorRealizationOneOfNonprincipal (t : ℕ+)
    (hN : (t : ℕ) * (u*v) ∣ N) (hp : ψ (-1) * φ (-1) = -1)
    (hψ : ψ ≠ 1) (hφ : φ.IsPrimitive) :
    CharacterRealization 1 (raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN))
      (productFactor 1 φ ψ t) := by
  let f := weightOneFromTorsion ψ φ (weightOneTorsionFamily (u*v))
  have hf := weightOneFromTorsion_eq_productFactor ψ φ hψ hφ hp
  let g := dilatedCharacterForm t hN f
  refine ⟨⟨g.val, ?_⟩, dilatedCharacterForm_coe_productFactor 1 φ ψ (fun h ↦ (by decide : ((1 : ℕ+) : ℕ) ≠ 2) h.1)
    (by simpa using hp) f hf t hN⟩
  have hχ : (raisedFactorCharacter ψ φ (dvd_refl (u*v))).changeLevel
      ((dvd_mul_left (u*v) (t : ℕ)).trans hN) =
        raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN) := by
    rw [raisedFactorCharacter, map_mul, ← DirichletCharacter.changeLevel_trans,
      ← DirichletCharacter.changeLevel_trans]
  exact hχ ▸ g.property

/-- A GP-normalized weight-one factor at any admissible level and dilation. -/
def productFactorRealizationOne (t : ℕ+) (hN : (t : ℕ) * (u*v) ∣ N) (hp : ψ (-1) * φ (-1) = -1)
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) :
    CharacterRealization 1 (raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN))
      (productFactor 1 φ ψ t) := by
  classical
  by_cases h : ψ = 1
  · have h' : φ ≠ 1 := by
      intro e
      rw [h, e, MulChar.one_apply isUnit_one.neg, MulChar.one_apply isUnit_one.neg] at hp
      norm_num at hp
    have hd : (t : ℕ) * (v*u) ∣ N := by rwa [Nat.mul_comm v u]
    let g := productFactorRealizationOneOfNonprincipal φ ψ t hd (by rwa [mul_comm]) h' hψ
    have he : raisedFactorCharacter φ ψ (dvd_of_mul_left_dvd hd) =
        raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN) := mul_comm _ _
    exact ⟨⟨g.val.val, he ▸ g.val.property⟩, g.property.trans (productFactor_one_swap ψ φ t)⟩
  · exact productFactorRealizationOneOfNonprincipal ψ φ t hN hp h hφ

/-- An explicit finite boundary for the weight-one construction, before dilation.
Use the nonprincipal character first. Swapping the characters gives the same GP function. -/
theorem constantTermAt_normalizedTorsionWeightOne (γ : SL(2, ℤ)) :
    constantTermAt γ (weightOneFromTorsion ψ φ (weightOneTorsionFamily (u*v))).val =
      (-(v : ℂ) / (4 * (u*v : ℕ) * gaussSum φ⁻¹ stdAddChar)) *
        ∑ a : Fin 2 → ZMod (u*v), TauCeti.EisensteinSeries.charWeight (u*v) ψ φ
          (Matrix.vecMul a ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod (u*v)))) *
          weightOnePointBoundary (a 0) (a 1) :=
  weightOneFromTorsion_boundary ψ φ _ γ (fun a ↦ weightOnePointExpansion _ a 0)

/-- Every parity-compatible primitive GP factor in positive weight, with its
prescribed underlying function and its product character raised to the target level. -/
def productFactorRealization (k t : ℕ+) (hN : (t : ℕ) * (u*v) ∣ N)
    (hp : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ)) (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) :
    CharacterRealization (k : ℕ) (raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN))
      (productFactor k φ ψ t) := by
  by_cases hk : 2 ≤ (k : ℕ)
  · exact productFactorRealizationOfTwoLe ψ φ k t hk hN hp hψ hφ
  · have he : k = 1 := Subtype.ext (by have h := k.pos; change (k : ℕ) = 1; omega)
    subst k
    exact productFactorRealizationOne ψ φ t hN (by simpa using hp) hψ hφ

end WeightTwoCusps.Eisenstein
