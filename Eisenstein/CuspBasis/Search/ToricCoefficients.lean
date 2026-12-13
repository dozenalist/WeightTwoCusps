module

public import Eisenstein.CuspBasis.Search.ToricPrimitive
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # From the toric divisor sums to the character Eisenstein coefficients

The positive coefficients in Borisov–Gunnells, Proposition 2.2, use two
residue classes, with relative sign determined by the weight. We treat one
class at a time. Factoring its gcd with the level gives the dilation, and
orthogonality on the remaining unit group gives the character coefficients.
-/

public noncomputable section
open DirichletCharacter
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Contribution of one residue class to a positive toric Fourier coefficient. -/
def progressionCoeff (k : ℕ+) (N a n : ℕ) : ℂ :=
  ∑ d ∈ n.divisors, if d ≡ a [MOD N] then (d : ℂ) ^ ((k : ℕ) - 1) else 0

/-- Positive Fourier coefficients of the primitive one-character factors and
all their level-compatible dilations, before the principal weight-two correction. -/
def primitiveFactorPrefixes (N : ℕ) (k : ℕ+) : Set (ℕ+ → ℂ) :=
  {v | ∃ (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)) (t : ℕ+),
    φ.IsPrimitive ∧ φ (-1) = (-1 : ℂ) ^ (k : ℕ) ∧ (t : ℕ) * (f : ℕ) ∣ N ∧
    v = fun n : ℕ+ => fourierCoeff k (1 : DirichletCharacter ℂ 1) φ t n}

private theorem progressionCoeff_unit (k : ℕ+) {L : ℕ} [NeZero L] (u : ℕ)
    (hu : u.Coprime L) (m : ℕ) :
    (L.totient : ℂ) * progressionCoeff k L u m =
      ∑ χ : DirichletCharacter ℂ L, χ ((u : ZMod L)⁻¹) *
        twistedDivisorSum ((k : ℕ) - 1) (1 : DirichletCharacter ℂ 1) χ m := by
  classical
  have one (d : ℕ) : (1 : DirichletCharacter ℂ 1) (d : ZMod 1) = 1 := by
    rw [Subsingleton.elim (d : ZMod 1) 1, map_one]
  simp only [progressionCoeff, twistedDivisorSum_apply, one, one_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,
    sum_char_inv_mul_char_eq ℂ ((ZMod.isUnit_iff_coprime u L).mpr hu)]
  by_cases h : d ≡ u [MOD L]
  · simp [h, (ZMod.natCast_eq_natCast_iff ..).mpr h.symm]
  · have ne : (u : ZMod L) ≠ d := fun e => h ((ZMod.natCast_eq_natCast_iff ..).mp e.symm)
    rw [ite_eq_right h, ite_eq_right ne, mul_zero, zero_mul]

private theorem progressionCoeff_dilate (k g : ℕ+) (L u n : ℕ) :
    progressionCoeff k (g * L) (g * u) n =
      if (g : ℕ) ∣ n then (g : ℂ) ^ ((k : ℕ) - 1) * progressionCoeff k L u (n / g)
      else 0 := by
  classical
  have divisor (d : ℕ) (h : d ≡ g * u [MOD g * L]) : (g : ℕ) ∣ d :=
    Nat.modEq_zero_iff_dvd.mp
      ((h.of_dvd (dvd_mul_right ..)).trans (dvd_mul_right ..).modEq_zero_nat)
  by_cases hgn : (g : ℕ) ∣ n
  · obtain ⟨m, rfl⟩ := hgn
    simp only [dvd_mul_right, ite_true, Nat.mul_div_cancel_left _ g.pos, progressionCoeff,
      ← Finset.sum_filter, Finset.mul_sum]
    apply Finset.sum_nbij' (· / (g : ℕ)) (fun j => (g : ℕ) * j)
    · intro d hd
      obtain ⟨hd, h⟩ := Finset.mem_filter.mp hd
      obtain ⟨j, rfl⟩ := divisor _ h
      simp only [Nat.mul_div_cancel_left _ g.pos, Finset.mem_filter, Nat.mem_divisors] at *
      exact ⟨⟨(Nat.dvd_of_mul_dvd_mul_left g.pos hd.1), right_ne_zero_of_mul hd.2⟩,
        h.mul_left_cancel' g.ne_zero⟩
    · intro j hj
      obtain ⟨hj, h⟩ := Finset.mem_filter.mp hj
      obtain ⟨dvd, pos⟩ := Nat.mem_divisors.mp hj
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left _ dvd, mul_ne_zero g.ne_zero pos⟩, h.mul_left' _⟩
    · intro d hd
      exact Nat.mul_div_cancel' (divisor _ (Finset.mem_filter.mp hd).2)
    · intro j _
      exact Nat.mul_div_cancel_left _ g.pos
    · intro d hd
      obtain ⟨j, rfl⟩ := divisor _ (Finset.mem_filter.mp hd).2
      simp [Nat.cast_mul, mul_pow, Nat.mul_div_cancel_left _ g.pos]
  · rw [ite_eq_right hgn, progressionCoeff]
    apply Finset.sum_eq_zero
    intro d hd
    exact ite_eq_right fun h => hgn ((divisor _ h).trans (Nat.mem_divisors.mp hd).1)

/-- For a residue class `g*u` modulo `g*L` with `u` a unit modulo `L`,
the toric divisor sum is a fixed linear combination of the dilated character
Fourier coefficients. The characters here can be imprimitive. -/
theorem progressionCoeff_eq_character_sum (k g : ℕ+) {L : ℕ} [NeZero L] (u : ℕ)
    (hu : u.Coprime L) {n : ℕ} (hn : n ≠ 0) :
    (L.totient : ℂ) * progressionCoeff k (g * L) (g * u) n =
      (g : ℂ) ^ ((k : ℕ) - 1) *
        ∑ χ : DirichletCharacter ℂ L, χ ((u : ZMod L)⁻¹) *
          fourierCoeff k (1 : DirichletCharacter ℂ 1) χ g n := by
  rw [progressionCoeff_dilate]
  by_cases hd : (g : ℕ) ∣ n
  · simp only [fourierCoeff, ite_eq_right hn, ite_eq_left hd]
    rw [mul_left_comm, progressionCoeff_unit k u hu]
  · simp [fourierCoeff, hn, hd]

open Classical in
/-- The signed pair of residue classes in the toric series eliminates every
character of the wrong parity. The same scalars work at every positive degree. -/
theorem toricCoeff_eq_parity_sum (k g : ℕ+) {L : ℕ} [NeZero L] (u : (ZMod L)ˣ)
    {n : ℕ} (hn : n ≠ 0) :
    (L.totient : ℂ) *
        (progressionCoeff k (g * L) (g * (u : ZMod L).val) n +
          (-1 : ℂ) ^ (k : ℕ) *
            progressionCoeff k (g * L) (g * ((-u : (ZMod L)ˣ) : ZMod L).val) n) =
      2 * (g : ℂ) ^ ((k : ℕ) - 1) *
        ∑ χ : DirichletCharacter ℂ L with χ (-1) = (-1 : ℂ) ^ (k : ℕ),
          χ ((u : ZMod L)⁻¹) * fourierCoeff k (1 : DirichletCharacter ℂ 1) χ g n := by
  classical
  rw [mul_add, mul_left_comm (L.totient : ℂ) ((-1 : ℂ) ^ (k : ℕ)),
    progressionCoeff_eq_character_sum k g _ (ZMod.val_coe_unit_coprime u) hn,
    progressionCoeff_eq_character_sum k g _ (ZMod.val_coe_unit_coprime (-u)) hn]
  have negInv : (((-u : (ZMod L)ˣ) : ZMod L))⁻¹ = -(u : ZMod L)⁻¹ := by
    rw [ZMod.inv_coe_unit, ZMod.inv_coe_unit]; rfl
  simp only [ZMod.natCast_zmod_val, negInv]
  rw [mul_left_comm ((-1 : ℂ) ^ (k : ℕ)), ← mul_add, mul_comm (2 : ℂ), mul_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rcases χ.even_or_odd with he | ho
  · rw [he.eval_neg]
    rcases Nat.even_or_odd (k : ℕ) with hw | hw <;>
      norm_num [show χ (-1) = 1 from he, hw.neg_one_pow, two_mul]
  · rw [ho.eval_neg]
    rcases Nat.even_or_odd (k : ℕ) with hw | hw <;>
      norm_num [show χ (-1) = -1 from ho, hw.neg_one_pow, two_mul]

/-- Every signed toric divisor sum, at all positive degrees simultaneously, is
in the complex span of the primitive character factors at the prescribed level.
Here the weight-two principal dilations still use the raw Fourier formula. -/
theorem toricCoefficients_mem_primitive_span (k g : ℕ+) {L : ℕ} [NeZero L] (u : (ZMod L)ˣ) :
    (fun n : ℕ+ => progressionCoeff k (g * L) (g * (u : ZMod L).val) n +
      (-1 : ℂ) ^ (k : ℕ) *
        progressionCoeff k (g * L) (g * ((-u : (ZMod L)ˣ) : ZMod L).val) n) ∈
      Submodule.span ℂ (primitiveFactorPrefixes (g * L) k) := by
  classical
  let S := Submodule.span ℂ (primitiveFactorPrefixes (g * L) k)
  let coeff (χ : DirichletCharacter ℂ L) (n : ℕ+) :=
    fourierCoeff k (1 : DirichletCharacter ℂ 1) χ g n
  have mem (χ : DirichletCharacter ℂ L) (par : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) :
      coeff χ ∈ S := by
    let : NeZero χ.conductor := ⟨conductor_ne_zero χ⟩
    let f : ℕ+ := ⟨χ.conductor, (conductor_ne_zero χ).bot_lt⟩
    let prim (t : ℕ) (n : ℕ+) :=
      fourierCoeff k (1 : DirichletCharacter ℂ 1) χ.primitiveCharacter (g * t.toPNat') n
    let scalar (t : ℕ) := (ArithmeticFunction.moebius t : ℂ) *
      (χ.primitiveCharacter (t : ZMod χ.conductor) * (t : ℂ) ^ ((k : ℕ) - 1))
    have eq : coeff χ = ∑ t ∈ (L / χ.conductor).divisors, scalar t • prim t := by
      funext n
      simpa [coeff, scalar, prim, Finset.sum_apply] using
        fourierCoeff_eq_primitive_dilations χ k g n.ne_zero
    rw [eq]
    apply S.sum_mem
    intro t ht
    apply S.smul_mem
    apply Submodule.subset_span
    refine ⟨f, χ.primitiveCharacter, g * t.toPNat', χ.primitiveCharacter_isPrimitive, ?_, ?_, rfl⟩
    · change χ.primitiveCharacter (-1) = _
      have cop : IsCoprime (-1 : ℤ) (L : ℤ) := isCoprime_one_left.neg_left
      have eq := χ.primitiveCharacter_apply_of_isCoprime cop
      simp only [Int.cast_neg, Int.cast_one] at eq
      exact eq.trans par
    · rw [PNat.mul_coe, PNat.toPNat'_coe (Nat.pos_of_mem_divisors ht)]
      exact primitive_dilation_level χ g ht
  let sum := ∑ χ : DirichletCharacter ℂ L with χ (-1) = (-1 : ℂ) ^ (k : ℕ),
    χ ((u : ZMod L)⁻¹) • coeff χ
  have hs : sum ∈ S := S.sum_mem fun χ h =>
    S.smul_mem _ (mem χ (Finset.mem_filter.mp h).2)
  have ht : (L.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos L)).ne'
  convert S.smul_mem ((2 * (g : ℂ) ^ ((k : ℕ) - 1)) / L.totient) hs using 1
  funext n
  simp only [sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, coeff]
  have he := toricCoeff_eq_parity_sum k g u n.ne_zero
  field_simp [ht]
  linear_combination he

end WeightTwoCusps.Eisenstein.CuspBasis.Search
