module

public import Dimension.Character.Arithmetic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Finite exponent tables for arbitrary complex Dirichlet characters -/

@[expose] public section

namespace WeightTwoCusps.CharacterKernel

variable {N m : ℕ} [NeZero N] [NeZero m]

/-- Exponent `j` represents the root `exp(2πij/m)`. -/
noncomputable def exponentEquiv (m : ℕ) [NeZero m] :
    Multiplicative (ZMod m) ≃* rootsOfUnity m ℂ :=
  (MulEquiv.ofBijective (ZMod.rootsOfUnityAddChar m).toMonoidHom
    (show Function.Bijective (ZMod.rootsOfUnityAddChar m).toMonoidHom from
      bijective_rootsOfUnityAddChar m)).trans (rootsOfUnityCircleEquiv m)

noncomputable def exponentEmbedding (m : ℕ) [NeZero m] : Multiplicative (ZMod m) →* ℂˣ :=
  (rootsOfUnity m ℂ).subtype.comp (exponentEquiv m).toMonoidHom

noncomputable def characterOfExponents (ρ : (ZMod N)ˣ →* Multiplicative (ZMod m)) :
    DirichletCharacter ℂ N := MulChar.ofUnitHom ((exponentEmbedding m).comp ρ)

/-- Only the finite exponent table is evaluated. -/
def ofExponents (ρ : (ZMod N)ˣ →* Multiplicative (ZMod m)) :
    CharacterKernel (characterOfExponents ρ) where
  contains a := if h : a.val.Coprime N then decide (ρ (ZMod.unitOfCoprime a.val h) = 1) else false
  mem_iff u := (ofUnitHom ρ (exponentEmbedding m)
    (Subtype.val_injective.comp (exponentEquiv m).injective)).mem_iff u

/-- Every complex character modulo a positive level has a finite exponent presentation. -/
theorem exists_exponents (χ : DirichletCharacter ℂ N) :
    ∃ ρ : (ZMod N)ˣ →* Multiplicative (ZMod (Fintype.card (ZMod N)ˣ)),
      characterOfExponents ρ = χ := by
  let m := Fintype.card (ZMod N)ˣ
  let α : (ZMod N)ˣ →* rootsOfUnity m ℂ := χ.toUnitHom.codRestrict _ fun u ↦ by
    rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one, map_one]
  refine ⟨(exponentEquiv m).symm.toMonoidHom.comp α, ?_⟩
  ext u
  rw [characterOfExponents, MulChar.ofUnitHom_coe]
  change (((exponentEquiv m) ((exponentEquiv m).symm (α u))).val : ℂ) = χ u
  rw [MulEquiv.apply_symm_apply]
  exact MulChar.coe_toUnitHom χ u

/-- An integer-valued character can be tested before the embedding into `ℂ`. -/
def ofIntValued {N : ℕ} (ρ : DirichletCharacter ℤ N) :
    CharacterKernel (ρ.ringHomComp (Int.castRingHom ℂ)) where
  contains a := decide (ρ a = 1)
  mem_iff u := by simp

/-- Inducing to a multiple of the level preserves the decidable kernel on units. -/
def changeLevel {N M : ℕ} [NeZero M] {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (h : N ∣ M) : CharacterKernel (DirichletCharacter.changeLevel h χ) where
  contains a := K.contains (a.val : ZMod N)
  mem_iff u := by
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    simpa only [ZMod.unitsMap_val, ZMod.cast_eq_val] using K.mem_iff (ZMod.unitsMap h u)

end WeightTwoCusps.CharacterKernel
