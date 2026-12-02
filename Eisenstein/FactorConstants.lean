module

public import Eisenstein.ProductBasisForm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm

/-! # Finite cusp constants for normalized, raised Eisenstein factors -/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open Complex ZMod TauCeti.EisensteinSeries
open scoped Real MatrixGroups

variable {u v N : ℕ} [NeZero u] [NeZero v] [NeZero N]

/-- The periodic weight in the constant row. Reduction separately to u and v
preserves the zero values at nonunits of either modulus. -/
def constantRowWeight (β : DirichletCharacter ℂ u) (α : DirichletCharacter ℂ v)
    (a : ZMod (u * v)) : ℂ :=
  β (ZMod.castHom (dvd_mul_right u v) (ZMod u) a) *
    α⁻¹ (ZMod.castHom (dvd_mul_left v u) (ZMod v) a)

private theorem normalization_cancel (k : ℕ) (hk : 0 < k) (G : ℂ) :
    (2 * (-2 * π * I) ^ k / (((k-1).factorial : ℂ) * (v : ℂ)^k) * G)⁻¹ *
      (-(2 * π * I) ^ k / k.factorial) =
      -((v : ℂ)^k) / (2 * (-1 : ℂ)^k * k * G) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  by_cases hG : G = 0
  · simp [hG]
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  rw [show (-2 * π * I : ℂ) = -1 * (2 * π * I) by ring, mul_pow, Nat.factorial_succ]
  push_cast
  field_simp [hπ, hv, hG, Nat.factorial_ne_zero]

/-- Constant of the actual GP-normalized weight-k factor at any integral cusp
matrix. The DFT, Bernoulli evaluations and Gauss sum are all finite. -/
theorem constantTermAt_raised_finite (k : ℕ+) (t : ℕ+)
    (β : DirichletCharacter ℂ u) (α : DirichletCharacter ℂ v)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hd : (t : ℕ) * (u * v) ∣ N) (γ : SL(2, ℤ)) :
    let g := Int.gcd (γ 1 0) t
    let c := γ 1 0 / g
    let a := (t : ℤ) * γ 0 0 / g
    ModularForm.constantTermAt γ (normalizedCharEisensteinSeriesMFRaise β α t hk hd) =
      if (v : ℤ) ∣ c then
        ((g : ℂ) / (t : ℕ)) ^ (k : ℕ) * (β ((-(c / v) : ℤ) : ZMod u) * α⁻¹ (a : ZMod v)) *
        (-((v : ℂ) ^ (k : ℕ)) / (2 * (-1 : ℂ)^(k : ℕ) * (k : ℕ) * gaussSum α⁻¹ stdAddChar)) *
        (((u * v : ℕ) : ℂ)⁻¹ * ∑ b : ZMod (u * v), dft (constantRowWeight β α) b *
          (((Polynomial.bernoulli (k : ℕ)).eval (residueFraction b) : ℚ) : ℂ)) else 0 := by
  dsimp only
  rw [normalizedCharEisensteinSeriesMFRaise_eq_smul, _root_.map_smul, smul_eq_mul,
    constantTermAt_charEisensteinSeriesMFRaise]
  split_ifs with h
  · have hW := periodicConstantRow (k := (k : ℕ)) (by omega) (constantRowWeight β α)
    simp only [constantRowWeight, map_intCast] at hW
    rw [hW, zpow_natCast]
    rw [← normalization_cancel (k : ℕ) k.pos]
    ring
  · simp

end WeightTwoCusps.Eisenstein
