module

public import Eisenstein.TorsionNormalized
public import Eisenstein.CuspProduct.Corrected
public import Eisenstein.CuspProduct.Character
public import Eisenstein.CuspBasis.HeckeColumn

/-! # Bundled realizations of PARI factors and product columns

Each realization records the modular form in its target character space and
the equality of its underlying function to the original PARI expression.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane DirichletCharacter TauCeti.EisensteinSeries

variable {N u v : ℕ} [NeZero N] [NeZero u] [NeZero v]

/-- A form with a prescribed nebentypus and prescribed underlying function. -/
abbrev CharacterRealization (w : ℤ) (χ : DirichletCharacter ℂ N) (F : ℍ → ℂ) :=
  {f : modFormCharSpace w χ.toUnitHom // (f.val : ℍ → ℂ) = F}

/-- The character of an admissible factor at its target level. -/
abbrev raisedFactorCharacter (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (h : u*v ∣ N) : DirichletCharacter ℂ N :=
  ψ.changeLevel ((dvd_mul_right u v).trans h) * φ.changeLevel ((dvd_mul_left v u).trans h)

variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

theorem level_eq_one_of_principal_primitive {m : ℕ} [NeZero m]
    {χ : DirichletCharacter ℂ m} (h : χ = 1) (hp : χ.IsPrimitive) : m = 1 := by
  rw [isPrimitive_def, h, conductor_one] at hp
  exact hp.symm

/-- The primitive-pair factor in every weight at least two, with the GP correction
for the conductor-one pair and with arbitrary admissible dilation. -/
def productFactorRealizationOfTwoLe (k t : ℕ+) (hk : 2 ≤ (k : ℕ))
    (hN : (t : ℕ) * (u*v) ∣ N) (hp : ψ (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ))
    (hψ : ψ.IsPrimitive) (hφ : φ.IsPrimitive) :
    CharacterRealization (k : ℕ) (raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN))
      (productFactor k φ ψ t) := by
  classical
  by_cases hk' : (k : ℕ) = 2
  · have he : k = 2 := Subtype.ext hk'
    subst k
    by_cases hboth : u = 1 ∧ v = 1
    · obtain ⟨rfl,rfl⟩ := hboth
      have ht : (t : ℕ) ∣ N := by simpa using hN
      let g := correctedE2AtGamma1 N (t : ℕ) ht
      refine ⟨⟨(-1 / 24 : ℂ) • g, ?_⟩, ?_⟩
      · have hc : (raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN)).toUnitHom = 1 := by
          rw [raisedFactorCharacter, ψ.level_one' rfl, φ.level_one' rfl, map_one, mul_one]
          ext
          simp
        rw [hc]
        exact Submodule.smul_mem _ _ (correctedE2AtGamma1_mem_charSpace _ ht)
      · simp only [productFactor, show ((2 : ℕ+) : ℕ) = 2 from rfl, and_self, ite_true]
        rfl
    · have hne : ψ ≠ 1 ∨ φ ≠ 1 := by
        by_cases h : ψ = 1
        · exact Or.inr fun h' ↦ hboth ⟨level_eq_one_of_principal_primitive h hψ,
            level_eq_one_of_principal_primitive h' hφ⟩
        · exact Or.inl h
      have hpar : ψ (-1) * φ (-1) = 1 := by simpa using hp
      let f := normalizedTorsionWeightTwo ψ φ (dvd_refl (u*v))
      let g := dilatedCharacterForm t hN f
      refine ⟨⟨g.val, ?_⟩,
        dilated_normalizedTorsionWeightTwo_eq_productFactor ψ φ dvd_rfl t hN hne hpar hφ⟩
      have hχ : (raisedFactorCharacter ψ φ (dvd_refl (u*v))).changeLevel
          ((dvd_mul_left (u*v) (t : ℕ)).trans hN) =
          raisedFactorCharacter ψ φ (dvd_of_mul_left_dvd hN) := by
        rw [raisedFactorCharacter, map_mul, ← changeLevel_trans, ← changeLevel_trans]
      exact hχ ▸ g.property
  · have hk3 : 3 ≤ ((k : ℕ) : ℤ) := by omega
    exact ⟨⟨normalizedCharEisensteinSeriesMFRaise ψ φ (t : ℕ) hk3 hN,
      normalizedCharEisensteinSeriesMFRaise_mem_modFormCharSpace ψ φ hk3 hN⟩,
      (productFactor_eq_raised k φ ψ t hk3 hN hp hφ).symm⟩

/-- Multiplication of the two underlying forms, followed by the optional
split-prime Hecke operator of the PARI column. -/
def realizedProductColumn {k l : ℤ} {w : ℕ} (hw : k + l = (w : ℤ)) (hwpos : 0 < w)
    {χ η : DirichletCharacter ℂ N} {F G : ℍ → ℂ}
    (left : CharacterRealization k χ F) (right : CharacterRealization l η G)
    (p : ℕ+) (hp : p = 1 ∨ ((p : ℕ).Prime ∧ ((p : ℕ) : ZMod N) = 1)) :
    CharacterRealization (w : ℤ) (χ * η) (productColumn w p F G) := by
  classical
  have fg : CharacterRealization (w : ℤ) (χ * η) (F * G) := by
    rw [← hw]
    have he : (χ * η).toUnitHom = χ.toUnitHom * η.toUnitHom := by ext; rfl
    refine ⟨⟨left.val.val.mul right.val.val, he ▸
      mul_mem_modFormCharSpace left.val.property right.val.property⟩, ?_⟩
    rw [ModularForm.coe_mul, left.property, right.property]
  by_cases h1 : p = 1
  · rw [h1, productColumn_one]
    exact fg
  · obtain ⟨hprime,hs⟩ := hp.resolve_left h1
    exact ⟨splitHeckeColumn hprime fg.val,
      (productColumn_eq_heckeTNat hwpos hprime hs fg.val fg.property).symm⟩

end WeightTwoCusps.Eisenstein
