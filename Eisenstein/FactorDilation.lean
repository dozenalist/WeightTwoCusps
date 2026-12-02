module

public import Eisenstein.ProductBasisForm
public import TauCeti.NumberTheory.ModularForms.Cusps.LevelRaise

/-! # Dilation of an ordinary GP factor with its character and cusp constants

A realization at its undilated level suffices for every admissible dilation.
The corrected trivial-pair weight-two factor has its own constant-term formula.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

variable {M N : ℕ} [NeZero M] [NeZero N] {w : ℤ} {χ : DirichletCharacter ℂ M}

/-- Apply z ↦ tz and read the original character on units reduced modulo M. -/
def dilatedCharacterForm (t : ℕ+) (hN : (t : ℕ) * M ∣ N)
    (f : modFormCharSpace w χ.toUnitHom) :
    modFormCharSpace w (χ.changeLevel ((dvd_mul_left M (t : ℕ)).trans hN)).toUnitHom := by
  refine ⟨TauCeti.ModularForm.levelRaise (t : ℕ)
    (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hN) f.val, ?_⟩
  rw [DirichletCharacter.changeLevel_toUnitHom]
  exact TauCeti.ModularForm.levelRaise_mem_modFormCharSpace_of_dvd hN _ f.property

theorem constantTermAt_dilatedCharacterForm (t : ℕ+) (hN : (t : ℕ) * M ∣ N)
    (f : modFormCharSpace w χ.toUnitHom) (γ δ : SL(2, ℤ))
    (ha : (t : ℤ) * γ 0 0 = δ 0 0 * Int.gcd (γ 1 0) t)
    (hc : γ 1 0 = δ 1 0 * Int.gcd (γ 1 0) t) :
    ModularForm.constantTermAt γ (dilatedCharacterForm t hN f).val =
      ((Int.gcd (γ 1 0) t : ℂ) / (t : ℕ)) ^ w * ModularForm.constantTermAt δ f.val :=
  ModularForm.constantTermAt_levelRaise _ _ γ δ ha hc

variable {u v : ℕ} [NeZero u] [NeZero v]

omit [NeZero M] [NeZero N] in
/-- Identify the dilated form as a function, including its constant coefficient.
In particular this applies to weight-one and ordinary weight-two realizations. -/
theorem dilatedCharacterForm_coe_productFactor (k : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (hcorr : ¬ ((k : ℕ) = 2 ∧ v = 1 ∧ u = 1))
    (hp : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ))
    (f : modFormCharSpace (k : ℕ) χ.toUnitHom)
    (hf : (f.val : ℍ → ℂ) = productFactor k α β 1)
    (t : ℕ+) (hN : (t : ℕ) * M ∣ N) :
    ((dilatedCharacterForm t hN f).val : ℍ → ℂ) = productFactor k α β t := by
  funext z
  change TauCeti.ModularForm.levelRaise _ _ f.val z = _
  rw [TauCeti.ModularForm.levelRaise_apply, congrFun hf]
  simpa only [productFactor, ite_eq_right hcorr, dite_eq_left hp] using
    (series_dilate_apply k β α t hp z).symm

end WeightTwoCusps.Eisenstein
