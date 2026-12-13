module

public import Eisenstein.Fourier
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Removing the imprimitive Euler factors in a toric Fourier coefficient -/

public noncomputable section
open DirichletCharacter
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

theorem sum_moebius_divisors (n : ℕ) :
    ∑ t ∈ n.divisors, (ArithmeticFunction.moebius t : ℂ) = if n = 1 then 1 else 0 := by
  have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta n
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← Int.cast_sum, h]
  split <;> simp

private theorem coprime_sieve (r d : ℕ) (hr : r ≠ 0) :
    (∑ t ∈ r.divisors, if t ∣ d then (ArithmeticFunction.moebius t : ℂ) else 0) =
      if d.Coprime r then 1 else 0 := by
  have hg : d.gcd r ≠ 0 := (Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero hr)).ne'
  have ds : r.divisors.filter (· ∣ d) = (d.gcd r).divisors := by
    ext t
    simp [Nat.mem_divisors, hg, hr, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, ds, sum_moebius_divisors]

private theorem primitive_sieve {L : ℕ} [NeZero L] (χ : DirichletCharacter ℂ L) (d : ℕ) :
    χ (d : ZMod L) = χ.primitiveCharacter (d : ZMod χ.conductor) *
      (∑ t ∈ (L / χ.conductor).divisors,
        if t ∣ d then (ArithmeticFunction.moebius t : ℂ) else 0) := by
  have hL := Nat.mul_div_cancel' χ.conductor_dvd_level
  have hr : L / χ.conductor ≠ 0 := fun h => NeZero.ne L (by simpa [h] using hL.symm)
  rw [coprime_sieve _ _ hr]
  by_cases h : d.Coprime L
  · have hc := χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr h)
    have hr' : d.Coprime (L / χ.conductor) :=
      h.coprime_dvd_right (Nat.div_dvd_of_dvd χ.conductor_dvd_level)
    rw [ite_eq_left hr', mul_one]
    exact_mod_cast hc.symm
  · rw [MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime d L).mp hu))]
    split_ifs with hr'
    · have hc : ¬d.Coprime χ.conductor := fun hc =>
        h (hL ▸ (Nat.coprime_mul_iff_right.mpr ⟨hc, hr'⟩))
      rw [MulChar.map_nonunit _ (fun hu => hc ((ZMod.isUnit_iff_coprime ..).mp hu)), zero_mul]
    · rw [mul_zero]

private theorem sum_multiples {f : ℕ} (φ : DirichletCharacter ℂ f) (e t n : ℕ) (ht : 0 < t) :
    (∑ d ∈ n.divisors, if t ∣ d then φ (d : ZMod f) * (d : ℂ) ^ e else 0) =
      φ (t : ZMod f) * (t : ℂ) ^ e *
        (if t ∣ n then twistedDivisorSum e (1 : DirichletCharacter ℂ 1) φ (n / t) else 0) := by
  classical
  by_cases htn : t ∣ n
  · obtain ⟨m, rfl⟩ := htn
    have one (j : ℕ) : (1 : DirichletCharacter ℂ 1) (j : ZMod 1) = 1 := by
      rw [Subsingleton.elim (j : ZMod 1) 1, map_one]
    rw [ite_eq_left (dvd_mul_right t m), Nat.mul_div_cancel_left _ ht,
      twistedDivisorSum_apply, Finset.mul_sum, ← Finset.sum_filter]
    apply Finset.sum_nbij' (· / t) (t * ·)
    · intro d hd
      obtain ⟨hd, j, rfl⟩ := Finset.mem_filter.mp hd
      rw [Nat.mul_div_cancel_left _ ht, Nat.mem_divisors]
      obtain ⟨dvd, ne⟩ := Nat.mem_divisors.mp hd
      exact ⟨Nat.dvd_of_mul_dvd_mul_left ht dvd, right_ne_zero_of_mul ne⟩
    · intro j hj
      obtain ⟨dvd, ne⟩ := Nat.mem_divisors.mp hj
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ dvd, mul_ne_zero ht.ne' ne⟩, dvd_mul_right ..⟩
    · intro d hd
      exact Nat.mul_div_cancel' (Finset.mem_filter.mp hd).2
    · exact fun j _ => Nat.mul_div_cancel_left _ ht
    · intro d hd
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hd).2
      simp [Nat.mul_div_cancel_left _ ht, one, mul_pow, mul_mul_mul_comm]
  · rw [ite_eq_right htn, mul_zero]
    exact Finset.sum_eq_zero fun d hd =>
      ite_eq_right fun h => htn (h.trans (Nat.mem_divisors.mp hd).1)

/-- Removing the Euler factors at the extra level gives a sum of dilated primitive series.
The coefficient accompanying each dilation is independent of the Fourier index. -/
theorem twistedDivisorSum_eq_primitive_dilations {L : ℕ} [NeZero L]
    (χ : DirichletCharacter ℂ L) (e n : ℕ) :
    twistedDivisorSum e (1 : DirichletCharacter ℂ 1) χ n =
      ∑ t ∈ (L / χ.conductor).divisors,
        (ArithmeticFunction.moebius t : ℂ) * (χ.primitiveCharacter (t : ZMod χ.conductor) *
          (t : ℂ) ^ e) * (if t ∣ n then
            twistedDivisorSum e (1 : DirichletCharacter ℂ 1) χ.primitiveCharacter (n / t)
          else 0) := by
  classical
  have one (d : ℕ) : (1 : DirichletCharacter ℂ 1) (d : ZMod 1) = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) 1, map_one]
  rw [twistedDivisorSum_apply]
  simp only [one, one_mul]
  calc
    _ = ∑ d ∈ n.divisors, ∑ t ∈ (L / χ.conductor).divisors, (ArithmeticFunction.moebius t : ℂ) *
        (if t ∣ d then χ.primitiveCharacter (d : ZMod χ.conductor) * (d : ℂ) ^ e else 0) := by
      apply Finset.sum_congr rfl
      intro d _
      rw [primitive_sieve χ d, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t ht
      rw [← Finset.mul_sum, sum_multiples _ _ _ _ (Nat.pos_of_mem_divisors ht)]
      simp only [mul_assoc]

local instance {L : ℕ} [NeZero L] (χ : DirichletCharacter ℂ L) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

/-- For positive Fourier indices, replacing the character by its primitive representative
uses exactly the oldform dilations dividing the quotient of the level by the conductor. -/
theorem fourierCoeff_eq_primitive_dilations {L : ℕ} [NeZero L] (χ : DirichletCharacter ℂ L)
    (k g : ℕ+) {n : ℕ} (hn : n ≠ 0) :
    fourierCoeff k (1 : DirichletCharacter ℂ 1) χ g n =
      ∑ t ∈ (L / χ.conductor).divisors,
        (ArithmeticFunction.moebius t : ℂ) * (χ.primitiveCharacter (t : ZMod χ.conductor) *
          (t : ℂ) ^ ((k : ℕ) - 1)) *
        fourierCoeff k (1 : DirichletCharacter ℂ 1) χ.primitiveCharacter (g * t.toPNat') n := by
  classical
  by_cases hg : (g : ℕ) ∣ n
  · obtain ⟨m, rfl⟩ := hg
    rw [fourierCoeff_mul _ _ _ _ (right_ne_zero_of_mul hn),
      twistedDivisorSum_eq_primitive_dilations]
    apply Finset.sum_congr rfl
    intro t ht
    rw [fourierCoeff, ite_eq_right hn, PNat.mul_coe,
      PNat.toPNat'_coe (Nat.pos_of_mem_divisors ht)]
    simp [Nat.mul_dvd_mul_iff_left g.pos, Nat.mul_div_mul_left _ _ g.pos]
  · rw [fourierCoeff_of_not_dvd _ _ _ hg]
    symm
    apply Finset.sum_eq_zero
    intro t _
    have hgt : ¬((g * t.toPNat' : ℕ+) : ℕ) ∣ n := fun h =>
      hg ((dvd_mul_right (g : ℕ) (t.toPNat' : ℕ)).trans h)
    rw [fourierCoeff_of_not_dvd _ _ _ hgt, mul_zero]

/-- Every dilation in the primitive expansion obeys the search's level-divisibility test. -/
theorem primitive_dilation_level {L t : ℕ} (χ : DirichletCharacter ℂ L) (g : ℕ)
    (ht : t ∈ (L / χ.conductor).divisors) : (g * t) * χ.conductor ∣ g * L := by
  rw [mul_assoc, mul_comm t]
  exact Nat.mul_dvd_mul_left _ (Nat.mul_dvd_of_dvd_div χ.conductor_dvd_level
    (Nat.mem_divisors.mp ht).1)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
