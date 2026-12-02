module

public import Eisenstein.ModularForm
public meta import Lean.Elab.Tactic.Simproc

/-! # Recognizing the character of an indexed Eisenstein product -/

@[expose] public noncomputable section

open TauCeti.EisensteinSeries DirichletCharacter

namespace WeightTwoCusps.Eisenstein

/-- The Dirichlet character of an indexed factor, raised to the common level. -/
def indexCharacter {N k : ℕ} (a : CharIndex N k) : DirichletCharacter ℂ N :=
  a.psi.changeLevel ((dvd_mul_right a.u a.v).trans
    ((dvd_mul_left (a.u * a.v) a.t).trans a.level_dvd)) *
  a.phi.changeLevel ((dvd_mul_left a.v a.u).trans
    ((dvd_mul_left (a.u * a.v) a.t).trans a.level_dvd))

@[simp] theorem indexCharacter_toUnitHom {N k : ℕ} (a : CharIndex N k) :
    (indexCharacter a).toUnitHom = a.nebentypus := a.nebentypus_def.symm

/-- Every character squares to the principal character when the unit group has order two. -/
theorem character_mul_self_of_totient_two {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (h : N.totient = 2) : χ * χ = 1 := by
  simpa only [ZMod.card_units_eq_totient, h, pow_two] using χ.pow_card_eq_one

end WeightTwoCusps.Eisenstein

end

public meta section

open Lean Meta Simp DirichletCharacter TauCeti.EisensteinSeries

namespace WeightTwoCusps.Eisenstein

/-- Expose the fields of a named index while keeping its Dirichlet characters intact. -/
simproc_decl exposeIndexCharacter (indexCharacter _) := fun e => do
  let a := e.appArg!
  let a' ← withTransparency .default (whnf a)
  if a == a' || !a'.isAppOf ``CharIndex.mk then return .continue
  return .visit { expr := mkApp e.appFn! a' }

/-- Recognize products of raised characters and quadratic squares at levels with totient two. -/
macro "eisenstein_product_character" : tactic => `(tactic| first
  | assumption
  | rfl
  | (simp only [↓ exposeIndexCharacter, indexCharacter, changeLevel_self, map_one, mul_one, one_mul]
     all_goals first
       | assumption
       | rfl
       | exact character_mul_self_of_totient_two _ (by decide +kernel)
       | ac_rfl))

end WeightTwoCusps.Eisenstein
