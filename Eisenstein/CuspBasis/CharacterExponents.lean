module

public import Eisenstein.ProductBasisForm

/-! # Checking products of catalogue characters on units

Read exponent tables in a common cyclic group. Character equality is then
certified by a finite test of integer residues, including after changing level.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.GP

open DirichletCharacter ZMod

/-- Exponents of the values of `χ` in the standard complex embedding. -/
structure CharacterExponents (m : ℕ) [NeZero m] {N : ℕ} (χ : DirichletCharacter ℂ N) where
  value : (ZMod N)ˣ → ZMod m
  correct : ∀ a : (ZMod N)ˣ, χ a = stdAddChar (value a)

namespace CharacterExponents

variable {N m r : ℕ} [NeZero m]

def principal : CharacterExponents m (1 : DirichletCharacter ℂ N) :=
  ⟨fun _ ↦ 0, fun a ↦ by simp [MulChar.one_apply a.isUnit]⟩

def catalogue [NeZero r] (E : (ZMod N)ˣ →* Multiplicative (ZMod r))
    (h : m / r * r = m) : CharacterExponents m (CharacterKernel.characterOfExponents E) where
  value a := ((m / r * (E a).toAdd.val : ℕ) : ZMod m)
  correct a := by
    rw [CharacterKernel.characterOfExponents, MulChar.ofUnitHom_coe]
    change stdAddChar (E a).toAdd = _
    let j := (E a).toAdd.val
    have hx := stdAddChar_coe (N := r) (j : ℤ)
    have hy := stdAddChar_coe (N := m) ((m/r * j : ℕ) : ℤ)
    simp only [Int.cast_natCast, j, natCast_zmod_val] at hx hy
    rw [hx, hy]
    congr 1
    push_cast
    field_simp [NeZero.ne r, NeZero.ne m]
    have he : ((m / r : ℕ) : ℂ) * (r : ℂ) = (m : ℂ) := by exact_mod_cast h
    rw [mul_assoc, mul_comm (r : ℂ) _, he]

def changeLevel {M : ℕ} {χ : DirichletCharacter ℂ N} (e : CharacterExponents m χ) (h : N ∣ M) :
    CharacterExponents m (χ.changeLevel h) :=
  ⟨fun a ↦ e.value (ZMod.unitsMap h a), fun a ↦ by
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd]
    simpa only [ZMod.unitsMap_def, Units.coe_map, MonoidHom.coe_ofClass, ZMod.castHom_apply] using
      e.correct (ZMod.unitsMap h a)⟩

def mul {χ η : DirichletCharacter ℂ N} (e : CharacterExponents m χ) (f : CharacterExponents m η) :
    CharacterExponents m (χ * η) :=
  ⟨fun a ↦ e.value a + f.value a, fun a ↦ by simp [e.correct, f.correct, AddChar.map_add_eq_mul]⟩

theorem eq_of_values {χ η : DirichletCharacter ℂ N} (e : CharacterExponents m χ)
    (f : CharacterExponents m η) (h : ∀ a, e.value a = f.value a) : χ = η := by
  apply MulChar.ext
  intro a
  rw [e.correct, f.correct, h]

end CharacterExponents
end WeightTwoCusps.Eisenstein.GP
