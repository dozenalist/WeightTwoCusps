module

public import Eisenstein.TorsionWeightOneFactor
public import Eisenstein.TorsionWeightOneModular
public import Eisenstein.TorsionWeightOneRows

/-! # Finite cusp constants of the character-weighted weight-one torsion family -/

@[expose] public noncomputable section

open Matrix Matrix.SpecialLinearGroup UpperHalfPlane ModularForm CongruenceSubgroup
open TauCeti.EisensteinSeries Complex ZMod
open scoped MatrixGroups Real

namespace WeightTwoCusps.Eisenstein

variable (N : ℕ) [NeZero N]

/-- The integral slash action on the modular forms of the torsion points. -/
def weightOneTorsionFamily : TorsionFamily N 1 where
  form a := torsionWeightOneMF N (liftTorsion a)
  slash a γ := by
    change torsionWeightOne N (liftTorsion a) ∣[(1 : ℤ)] γ = _
    rw [torsionWeightOne_slash]
    apply torsionWeightOne_congr
    intro i
    have h := congrFun (intCast_comp_vecMul (N := N) (liftTorsion a) γ) i
    rw [show (↑) ∘ liftTorsion a = a from funext (fun _ ↦ by simp [liftTorsion])] at h
    simpa [liftTorsion] using h

variable {N}

/-- The constant at infinity of an individual torsion point, in units of πi/N. -/
def weightOnePointBoundary (a b : ZMod N) : ℂ :=
  if a = 0 then (stdAddChar b + 1) / (stdAddChar b - 1) else 2 * a.val / (N : ℂ) - 1

theorem torsionWeightOneFourierCoeff_zero_eq (a b : ZMod N) :
    torsionWeightOneFourierCoeff N a b 0 = (π * Complex.I / N) * weightOnePointBoundary a b := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  by_cases ha : a = 0
  · simp only [torsionWeightOneFourierCoeff, ha, weightOnePointBoundary, ite_true]
    rw [mul_div_assoc (π : ℂ) (b.val : ℂ) (N : ℂ), Complex.cot_pi_eq_exp_ratio]
    have h := ZMod.stdAddChar_coe (N := N) (b.val : ℤ)
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at h
    rw [show exp (2 * π * Complex.I * ((b.val : ℂ) / N)) = stdAddChar b by
      rw [h]; congr 1; ring]
    by_cases hb : stdAddChar b = 1
    · simp [hb]
    · field_simp [hN, I_ne_zero, sub_ne_zero.mpr hb, sub_ne_zero.mpr (Ne.symm hb)]
      ring_nf
      simp [I_sq, add_comm]
  · simp only [torsionWeightOneFourierCoeff, ha, weightOnePointBoundary, ite_true, ite_false]
    ring

private theorem boundary_at_one (f : ModularForm (CongruenceSubgroup.Gamma N) 1) :
    constantTermAt 1 f = (qExpansion N f).coeff 0 := by
  have hp : (N : ℝ) ∈ ((CongruenceSubgroup.Gamma N).map (mapGL ℝ)).strictPeriods := by simp [strictPeriods_Gamma]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [constantTermAt_eq_valueAtInfty, coe_translate, map_one, SlashAction.slash_one,
    qExpansion_coeff_zero hN (ModularFormClass.analyticAt_cuspFunction_zero f hN hp)
      (SlashInvariantFormClass.periodic_comp_ofComplex f hp)]

variable {u v : ℕ} [NeZero u] [NeZero v]

/-- Normalizing the weighted family cancels the common period in every cusp constant. -/
theorem weightOneFromTorsion_boundary (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v)
    (F : TorsionFamily (u*v) 1) (γ : SL(2, ℤ))
    (hzero : ∀ a, (qExpansion (u*v : ℕ) (F.form a)).coeff 0 =
      torsionWeightOneFourierCoeff (u*v) (a 0) (a 1) 0) :
    constantTermAt γ (weightOneFromTorsion ψ φ F).val =
      (-(v : ℂ) / (4 * (u*v : ℕ) * gaussSum φ⁻¹ stdAddChar)) *
        ∑ a : Fin 2 → ZMod (u*v), charWeight (u*v) ψ φ (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod (u*v)))) *
          weightOnePointBoundary (a 0) (a 1) := by
  change constantTermAt γ ((torsionWeightOneScale φ)⁻¹ • (F.characterForm ψ φ (dvd_refl _)).val) = _
  rw [_root_.map_smul, smul_eq_mul, F.characterForm_boundary]
  simp_rw [boundary_at_one, hzero, torsionWeightOneFourierCoeff_zero_eq,
    mul_left_comm (charWeight (u*v) ψ φ _)]
  rw [← Finset.mul_sum, ← mul_assoc]
  congr 1
  by_cases hg : gaussSum φ⁻¹ stdAddChar = 0
  · simp [torsionWeightOneScale, hg]
  · have hv : (v : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
    have hu : (u : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
    push_cast
    simp only [torsionWeightOneScale]
    field_simp [hg,hv,hu,Real.pi_ne_zero,I_ne_zero]


end WeightTwoCusps.Eisenstein
