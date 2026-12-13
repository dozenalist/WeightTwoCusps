module

public import Eisenstein.CuspBasis.Search.ToricConvolution
public import Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricSpan
import all Eisenstein.CuspBasis.Search.ToricFactors
import Eisenstein.Tactic.ProductCoefficient

/-! # Holomorphic representatives of signed toric divisor series

For a nonzero residue, the reduced level is greater than one. The Möbius
sum over that level kills the full-level weight-two correction. This gives
an ordinary modular form for each toric series except the zero residue in
weight two.
-/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane DirichletCharacter
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ} [NeZero N]

private theorem principal_sieve_mem_range {L : ℕ} (g : ℕ+) (level : (g : ℕ) * L ∣ N)
    (hL : L ≠ 1) :
    (fun n : ℕ+ => ∑ t ∈ L.divisors,
      (ArithmeticFunction.moebius t : ℂ) * (t : ℂ) *
        fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1)
          (g * t.toPNat') n) ∈ LinearMap.range (positiveCoeffs (N := N) 2) := by
  let S := LinearMap.range (positiveCoeffs (N := N) 2)
  let E (t : ℕ+) (n : ℕ+) :=
    fourierCoeff 2 (1 : DirichletCharacter ℂ 1) (1 : DirichletCharacter ℂ 1) t n
  have diff (t : ℕ+) (ht : (t : ℕ) ∣ N) : E 1 - (t : ℂ) • E t ∈ S := by
    let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1)
      (1 : DirichletCharacter ℂ 1) 2 t (by simpa using ht) levelOne_parity_two
        isPrimitive_one_level_one isPrimitive_one_level_one
    refine ⟨R.val.val, ?_⟩
    funext n
    rw [positiveCoeffs_apply, R.property, coeff_corrected_factor]
    by_cases ht : (t : ℕ) ∣ (n : ℕ) <;>
      simp [E, fourierCoeff, n.ne_zero, ht, twistedDivisorSum_modOne_eq_sigma] <;> ring
  have hm (t : ℕ) (ht : t ∈ L.divisors) :
      E 1 - ((g : ℂ) * t) • E (g * t.toPNat') ∈ S := by
    have lev : ((g * t.toPNat' : ℕ+) : ℕ) ∣ N := by
      rw [PNat.mul_coe, PNat.toPNat'_coe (Nat.pos_of_mem_divisors ht)]
      exact (Nat.mul_dvd_mul_left _ (Nat.dvd_of_mem_divisors ht)).trans level
    simpa only [PNat.mul_coe, PNat.toPNat'_coe (Nat.pos_of_mem_divisors ht), Nat.cast_mul]
      using diff _ lev
  convert S.smul_mem (-(g : ℂ)⁻¹) (S.sum_mem fun t ht =>
    S.smul_mem (ArithmeticFunction.moebius t : ℂ) (hm t ht)) using 1
  funext n
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_moebius_divisors, ite_eq_right hL,
    zero_mul, zero_sub, neg_mul_neg, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have hg : (g : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr g.ne_zero
  unfold E
  field_simp

private theorem primitive_sieve_mem_range {L f : ℕ} [NeZero f] (k g : ℕ+)
    (level : (g : ℕ) * L ∣ N) (hf : f ∣ L)
    (h : (k : ℕ) ≠ 2 ∨ L ≠ 1) (φ : DirichletCharacter ℂ f) (prim : φ.IsPrimitive)
    (par : φ (-1) = (-1 : ℂ) ^ (k : ℕ)) :
    (fun n : ℕ+ => ∑ t ∈ (L / f).divisors,
      (ArithmeticFunction.moebius t : ℂ) * (φ (t : ZMod f) * (t : ℂ) ^ ((k : ℕ) - 1)) *
        fourierCoeff k (1 : DirichletCharacter ℂ 1) φ (g * t.toPNat') n) ∈
      LinearMap.range (positiveCoeffs (N := N) k) := by
  by_cases hp : (k : ℕ) = 2 ∧ f = 1
  · obtain ⟨hk, rfl⟩ := hp
    obtain rfl : k = 2 := Subtype.ext hk
    obtain rfl : φ = 1 := φ.level_one' rfl
    have one (t : ℕ) : (1 : DirichletCharacter ℂ 1) (t : ZMod 1) = 1 := by
      rw [Subsingleton.elim (t : ZMod 1) 1, map_one]
    simpa [one] using principal_sieve_mem_range g level (h.resolve_left (by simp))
  let S := LinearMap.range (positiveCoeffs (N := N) k)
  have mem (t : ℕ) (ht : t ∈ (L / f).divisors) :
      (fun n : ℕ+ => fourierCoeff k (1 : DirichletCharacter ℂ 1) φ (g * t.toPNat') n) ∈ S := by
    have lev : ((g * t.toPNat' : ℕ+) : ℕ) * (1 * f) ∣ N := by
      rw [PNat.mul_coe, PNat.toPNat'_coe (Nat.pos_of_mem_divisors ht), one_mul,
        mul_assoc, mul_comm t]
      exact (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_of_dvd_div hf
        (Nat.dvd_of_mem_divisors ht))).trans level
    have hpar : (1 : DirichletCharacter ℂ 1) (-1) * φ (-1) = (-1 : ℂ) ^ (k : ℕ) := by
      simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using par
    let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1) φ k
      (g * t.toPNat') lev hpar isPrimitive_one_level_one prim
    refine ⟨R.val.val, ?_⟩
    funext n
    rw [positiveCoeffs_apply, R.property]
    exact qExpansion_productFactor_coeff _ _ _ _ (fun e => hp ⟨e.1, e.2.1⟩) hpar n
  convert S.sum_mem fun t ht => S.smul_mem ((ArithmeticFunction.moebius t : ℂ) *
    (φ (t : ZMod f) * (t : ℂ) ^ ((k : ℕ) - 1))) (mem t ht) using 1
  funext n
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

open Classical in
private theorem toric_parity_sum_mem_range {L : ℕ} [NeZero L] (k g : ℕ+)
    (level : (g : ℕ) * L ∣ N) (h : (k : ℕ) ≠ 2 ∨ L ≠ 1) (u : (ZMod L)ˣ) :
    (fun n : ℕ+ => progressionCoeff k (g * L) (g * (u : ZMod L).val) n +
      (-1 : ℂ) ^ (k : ℕ) *
        progressionCoeff k (g * L) (g * ((-u : (ZMod L)ˣ) : ZMod L).val) n) ∈
      LinearMap.range (positiveCoeffs (N := N) k) := by
  let S := LinearMap.range (positiveCoeffs (N := N) k)
  have mem (χ : DirichletCharacter ℂ L) (par : χ (-1) = (-1 : ℂ) ^ (k : ℕ)) :
      (fun n : ℕ+ => fourierCoeff k (1 : DirichletCharacter ℂ 1) χ g n) ∈ S := by
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have p : χ.primitiveCharacter (-1) = (-1 : ℂ) ^ (k : ℕ) := by
      have eq := χ.primitiveCharacter_apply_of_isCoprime
        (show IsCoprime (-1 : ℤ) (L : ℤ) from isCoprime_one_left.neg_left)
      simp only [Int.cast_neg, Int.cast_one] at eq
      exact eq.trans par
    convert primitive_sieve_mem_range k g level χ.conductor_dvd_level h _
      χ.primitiveCharacter_isPrimitive p using 1
    funext n
    exact fourierCoeff_eq_primitive_dilations χ k g n.ne_zero
  have ht : (L.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos L)).ne'
  convert S.smul_mem ((2 * (g : ℂ) ^ ((k : ℕ) - 1)) / L.totient)
    (S.sum_mem (t := Finset.univ.filter fun χ : DirichletCharacter ℂ L =>
      χ (-1) = (-1 : ℂ) ^ (k : ℕ)) fun χ hχ => S.smul_mem (χ ((u : ZMod L)⁻¹))
        (mem χ (Finset.mem_filter.mp hχ).2)) using 1
  funext n
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have he := toricCoeff_eq_parity_sum k g u n.ne_zero
  field_simp
  linear_combination he

/-- Signed toric coefficients are realized at their given level unless the
weight is two and the residue is zero. Only positive coefficients are prescribed. -/
theorem exists_toricSeries_modularForm (w : ℕ+) (a : ZMod N) (h : (w : ℕ) ≠ 2 ∨ a ≠ 0) :
    ∃ F : ModularForm (Gamma1 N) (w : ℕ), ∀ n : ℕ+,
      (qExpansion 1 F).coeff n = (toricSeries w a).coeff n := by
  let g : ℕ+ := ⟨a.val.gcd N, Nat.gcd_pos_of_pos_right _ (NeZero.pos N)⟩
  have gd : (g : ℕ) ∣ N := Nat.gcd_dvd_right ..
  have ga : (g : ℕ) ∣ a.val := Nat.gcd_dvd_left ..
  let L := N / g
  have : NeZero L := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) gd) g.pos).ne'⟩
  have lev : (g : ℕ) * L = N := Nat.mul_div_cancel' gd
  have hL : (w : ℕ) ≠ 2 ∨ L ≠ 1 := h.imp_right fun ha hl => by
    apply ha
    have hg : (g : ℕ) = N := by simpa [hl] using lev
    have ha' : N ∣ a.val := hg.symm.dvd.trans ga
    simpa using (ZMod.natCast_eq_zero_iff a.val N).mpr ha'
  have cop : (a.val / g).Coprime L := Nat.coprime_div_gcd_div_gcd g.pos
  let u := ZMod.unitOfCoprime (a.val / g) cop
  obtain ⟨F, hF⟩ := toric_parity_sum_mem_range w g lev.dvd hL u
  refine ⟨F, fun n => ?_⟩
  have pos : (g : ℕ) * (u : ZMod L).val ≡ a.val [MOD N] := by
    have e : (u : ZMod L).val ≡ a.val / g [MOD L] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime])
    simpa [lev, Nat.mul_div_cancel' ga] using e.mul_left' (g : ℕ)
  have cancel : ((u : ZMod L).val + ((-u : (ZMod L)ˣ) : ZMod L).val) ≡ 0 [MOD L] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simp)
  have scaled := cancel.mul_left' (g : ℕ)
  rw [lev, Nat.mul_add, Nat.mul_zero] at scaled
  have both := (ZMod.natCast_eq_natCast_iff ..).mpr scaled
  rw [Nat.cast_add, (ZMod.natCast_eq_natCast_iff ..).mpr pos, ZMod.natCast_zmod_val,
    Nat.cast_zero] at both
  have neg : (g : ℕ) * ((-u : (ZMod L)ˣ) : ZMod L).val ≡ (-a).val [MOD N] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by rw [ZMod.natCast_zmod_val]; linear_combination both)
  rw [← positiveCoeffs_apply w F n, hF, toricSeries_coeff]
  dsimp only
  rw [lev, progressionCoeff_congr w pos, progressionCoeff_congr w neg]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
