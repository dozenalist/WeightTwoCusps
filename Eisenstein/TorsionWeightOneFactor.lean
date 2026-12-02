module

public import Eisenstein.TorsionFamily
public import Eisenstein.WeightOneCharacterFourier
public import Eisenstein.FactorDilation

/-! # Weight-one character Eisenstein factors from torsion-point expansions -/

@[expose] public noncomputable section

open UpperHalfPlane DirichletCharacter Complex ZMod
open scoped Real

namespace WeightTwoCusps.Eisenstein

variable {u v : ℕ} [NeZero u] [NeZero v]
variable (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)

variable (F : TorsionFamily (u*v) 1)

def weightOneFromTorsion : modFormCharSpace 1
    (ψ.changeLevel (dvd_mul_right u v) * φ.changeLevel (dvd_mul_left v u)).toUnitHom :=
  (torsionWeightOneScale φ)⁻¹ • F.characterForm ψ φ (dvd_refl _)

private theorem coeff_from_torsion (n : ℕ) :
    (qExpansion 1 (weightOneFromTorsion ψ φ F).val).coeff n =
      (torsionWeightOneScale φ)⁻¹ *
        ∑ a, TauCeti.EisensteinSeries.charWeight (u*v) ψ φ a *
          (qExpansion (u*v : ℕ) (F.form a)).coeff (u*v*n) := by
  rw [weightOneFromTorsion, Submodule.coe_smul, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map (u*v)),
    PowerSeries.coeff_smul, smul_eq_mul, ← qExpansion_period_level_coeff,
    F.characterForm_level_coeff]

/-- Character projection of the constant and positive Fourier coefficients of the torsion points. -/
theorem weightOneFromTorsion_coe (hψ : ψ ≠ 1) (hφ : φ.IsPrimitive)
    (hp : ψ (-1) * φ (-1) = -1)
    (hzero : ∀ a : Fin 2 → ZMod (u*v), a 0 ≠ 0 →
      (qExpansion (u*v : ℕ) (F.form a)).coeff 0 =
        (2 * π * Complex.I / (u*v : ℕ)) * ((a 0).val / ((u*v : ℕ) : ℂ) - 1/2))
    (hpos : ∀ (n : ℕ), n ≠ 0 → ∀ a : Fin 2 → ZMod (u*v),
      (qExpansion (u*v : ℕ) (F.form a)).coeff n = (-2 * π * Complex.I / (u*v : ℕ)) *
        ∑ d ∈ n.divisors,
          ((if ((n/d : ℕ) : ZMod (u*v)) = a 0 then stdAddChar (a 1 * (d : ZMod (u*v))) else 0) -
           (if ((n/d : ℕ) : ZMod (u*v)) = -a 0 then stdAddChar (-(a 1 * (d : ZMod (u*v)))) else 0))) :
    ((weightOneFromTorsion ψ φ F).val : ℍ → ℂ) = productFactor 1 φ ψ 1 := by
  have hscale := torsionWeightOneScale_ne_zero φ hφ
  have hc (n : ℕ) : (qExpansion 1 (weightOneFromTorsion ψ φ F).val).coeff n =
      fourierCoeff 1 ψ φ 1 n := by
    rw [coeff_from_torsion]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.mul_zero, fourierCoeff_zero]
      rw [weightOneWeighted_constant ψ φ hψ hφ _ hzero, inv_mul_cancel_left₀ hscale]
    · have hnn : u*v*n ≠ 0 := mul_ne_zero (NeZero.ne (u*v)) hn
      rw [weightOneWeighted_positive ψ φ hφ hp n hn _ (hpos _ hnn), inv_mul_cancel_left₀ hscale]
      simp [fourierCoeff, hn]
  have hpar : ψ (-1) * φ (-1) = (-1 : ℂ) ^ ((1 : ℕ+) : ℕ) := by simpa using hp
  simp only [productFactor, show ((1 : ℕ+) : ℕ) ≠ 2 by decide, false_and, ite_false,
    dite_eq_left hpar]
  funext z
  have hs := ModularForm.hasSum_qExpansion (weightOneFromTorsion ψ φ F).val one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map (u*v)) z
  simp_rw [hc] at hs
  exact hs.unique (hasSum_series 1 ψ φ 1 hpar z)

end WeightTwoCusps.Eisenstein
