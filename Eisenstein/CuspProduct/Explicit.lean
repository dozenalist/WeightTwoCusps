module

public import Eisenstein.ModularForm
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.ConstantTerm
import Mathlib.RingTheory.Int.Basic

/-! # Denominator support of character Eisenstein series at the cusps -/

public section

open scoped MatrixGroups
open Matrix.SpecialLinearGroup TauCeti.EisensteinSeries ModularForm

namespace WeightTwoCusps.Eisenstein

private theorem nat_support {c : ℤ} {g v u : ℕ} (hg : 0 < g) (hv : 0 < v)
    (hgc : (g : ℤ) ∣ c) (hvc : (v : ℤ) ∣ c / g)
    (hunit : IsUnit ((-(c / g / v) : ℤ) : ZMod u)) :
    g * v ∣ c.natAbs ∧ Nat.Coprime (c.natAbs / (g * v)) u := by
  obtain ⟨j, hj⟩ := hvc
  have hc : c = (g : ℤ) * v * j := by
    calc
      c = (c / g) * g := (Int.ediv_mul_cancel hgc).symm
      _ = _ := by rw [hj]; ring
  have hq : c / g / v = j := by
    rw [hj, Int.mul_ediv_cancel_left _ (by exact_mod_cast hv.ne')]
  rw [hq, ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime] at hunit
  have hc' : c.natAbs = g * v * j.natAbs := by simp [hc, Int.natAbs_mul]
  rw [hc', Nat.mul_div_cancel_left _ (Nat.mul_pos hg hv)]
  exact ⟨dvd_mul_right _ _, by simpa using hunit.symm⟩

/-- At a cusp with denominator `c`, divide by `gcd(c,t)` for the dilation.
A nonzero constant requires the result to be divisible by the second modulus
and its quotient to be coprime to the first modulus. -/
theorem support_of_constantTermAt_ne_zero {N k : ℕ} [NeZero N] (a : CharIndex N k)
    (hk : 3 ≤ (k : ℤ)) (γ : SL(2, ℤ)) (h : constantTermAt γ (a.form hk) ≠ 0) :
    let C := (γ 1 0).natAbs
    let g := C.gcd a.t
    g * a.v ∣ C ∧ Nat.Coprime (C / (g * a.v)) a.u := by
  let : NeZero a.v := NeZero.of_dvd (dvd_of_mul_left_dvd (dvd_of_mul_left_dvd a.level_dvd))
  let : NeZero a.t := NeZero.of_dvd (dvd_of_mul_right_dvd a.level_dvd)
  rw [CharIndex.form_def, normalizedCharEisensteinSeriesMFRaise_eq_smul, map_smul,
    constantTermAt_charEisensteinSeriesMFRaise] at h
  by_cases hv : (a.v : ℤ) ∣ γ 1 0 / Int.gcd (γ 1 0) a.t
  · have hu : IsUnit ((-(γ 1 0 / Int.gcd (γ 1 0) a.t / a.v) : ℤ) : ZMod a.u) := by
      by_contra hn
      exact h (by simp only [ite_eq_left hv, MulChar.map_nonunit a.psi hn, zero_mul, mul_zero,
        smul_zero])
    simpa only [Int.gcd, Int.natAbs_natCast] using
      nat_support (Int.gcd_pos_of_ne_zero_right (γ 1 0) (Nat.cast_ne_zero.mpr (NeZero.ne a.t)))
        (NeZero.pos a.v) (Int.gcd_dvd_left (γ 1 0) (a.t : ℤ)) hv hu
  · simp [hv] at h

end WeightTwoCusps.Eisenstein
