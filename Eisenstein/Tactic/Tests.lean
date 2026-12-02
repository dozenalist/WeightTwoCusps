module

import Eisenstein.Tactic.Coefficient
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! # Regression tests for Eisenstein coefficient evaluation -/

set_option linter.privateModule false

open WeightTwoCusps WeightTwoCusps.Eisenstein UpperHalfPlane
open TauCeti.EisensteinSeries

noncomputable section

private abbrev unitChar := (1 : DirichletCharacter ℂ 1)
private abbrev chi4 : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private theorem chi4_odd : chi4 (-1) = -1 := by
  change ((-1 : ℤ) : ℂ) = -1
  norm_num

private def chi4Table : CharacterTable chi4 where
  values := ![0, 1, 0, -1]
  correct i := by
    fin_cases i <;> norm_num [chi4, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]

private theorem weightThreeParity : unitChar (-1) * chi4 (-1) = (-1 : ℂ) ^ (3 : ℕ) := by
  rw [chi4_odd, MulChar.one_apply isUnit_one.neg]
  norm_num

-- Both placements of the odd character give the same constant in weight one.
example : (qExpansion 1 (ofCharacter 1 chi4 (by simpa using chi4_odd))).coeff 0 = 1/4 := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

example : (qExpansion 1 (series 1 chi4 unitChar 1 (by
    rw [chi4_odd, MulChar.one_apply isUnit_one.neg]; norm_num))).coeff 0 = 1/4 := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

private theorem chi4Prefix :
    first_coeffs 6 (series 3 unitChar chi4 1 weightThreeParity) = [-1/4, 1, 1, -8, 1, 26] := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

example : (qExpansion 1 (series 3 unitChar chi4 1 weightThreeParity)).coeff 5 = 26 := by
  eisenstein_coeff using chi4Prefix

example : first_coeffs 3 (series 3 unitChar chi4 1 weightThreeParity) = [-1/4, 1, 1] := by
  eisenstein_coeff using chi4Prefix

example : first_coeffs 8 (series 3 unitChar chi4 1 weightThreeParity) =
    [-1/4, 1, 1, -8, 1, 26, -8, -48] := by
  eisenstein_coeff extending chi4Prefix [chi4Table.apply_nat, chi4Table]

example : (qExpansion 1 (series 3 unitChar chi4 2 weightThreeParity)).coeff 7 = 0 := by
  eisenstein_coeff

example : (qExpansion 1 (series 3 unitChar chi4 2 weightThreeParity)).coeff 18 = 73 := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

example : (qExpansion 1 (series 2 chi4 chi4 1 (by rw [chi4_odd]; norm_num))).coeff 3 = -4 := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

-- A character supplied abstractly can be evaluated from its values at the prime factors.
example (ψ : DirichletCharacter ℂ 5) (h : ψ (2 : ℕ) = Complex.I) :
    DirichletCharacter.twistedDivisorSum 2 ψ unitChar 4 = 15 + 4 * Complex.I := by
  eisenstein_coeff [h, Complex.I_sq]

-- These coefficients belong to the bundled modular forms in Mathlib and TauCeti.
example : (qExpansion 1 ModularForm.E₄).coeff 0 = 1 := by eisenstein_coeff
example : (qExpansion 1 ModularForm.E₄).coeff 6 = 60480 := by eisenstein_coeff
example : (qExpansion 1 ModularForm.E₆).coeff 1 = -504 := by eisenstein_coeff
example : (qExpansion 1 (ModularForm.E (k := 12) (by decide))).coeff 1 = 65520/691 := by
  eisenstein_coeff

example : (qExpansion 1 _root_.EisensteinSeries.E2).coeff 4 = -168 := by eisenstein_coeff
example : (qExpansion 1 (correctedE2 3)).coeff 0 = -2 := by eisenstein_coeff
example : (qExpansion 1 (correctedE2 3)).coeff 6 = -72 := by eisenstein_coeff
example : (qExpansion 1 (correctedE2 54)).coeff 54 = -1584 := by eisenstein_coeff

private def raisedIndex : CharIndex 6 4 where
  u := 1
  v := 1
  t := 2
  psi := unitChar
  phi := unitChar
  psi_primitive := DirichletCharacter.isPrimitive_one_level_one
  phi_primitive := DirichletCharacter.isPrimitive_one_level_one
  parity := by rw [MulChar.one_apply isUnit_one.neg]; norm_num
  level_dvd := by decide

example : (qExpansion 1 (modularForm raisedIndex (by decide))).coeff 0 = 1/240 := by
  eisenstein_coeff [raisedIndex]
example : (qExpansion 1 (modularForm raisedIndex (by decide))).coeff 6 = 28 := by
  eisenstein_coeff [raisedIndex]

-- At a prime dividing the level, the placement of an imprimitive character matters.
private abbrev principal4 := (1 : DirichletCharacter ℂ 4)
private theorem principal4_even : principal4 (-1) = (-1 : ℂ) ^ (4 : ℕ) := by
  rw [MulChar.one_apply isUnit_one.neg]
  norm_num

example : (qExpansion 1 (complementaryCharacterForm (k := 4) principal4 (by decide))).coeff 4 =
    64 := by eisenstein_coeff [principal4_even]
example : (qExpansion 1 (ofCharacter 4 principal4 principal4_even)).coeff 4 = 1 := by
  eisenstein_coeff
example : (qExpansion 1 (normalizedCharEisensteinSeriesMF (N := 6) (k := 4)
    unitChar unitChar (by decide) (by decide))).coeff 0 = 1/240 := by eisenstein_coeff
example : (qExpansion 1 (normalizedCharEisensteinSeriesMFRaise (N := 6) (k := 4)
    unitChar unitChar 2 (by decide) (by decide))).coeff 6 = 28 := by eisenstein_coeff

example : (qExpansion 1 (WeightTwoCusps.Eisenstein.eisensteinSeries 0 unitChar)).coeff 0 = 1 := by
  eisenstein_coeff
example : (qExpansion 1 (WeightTwoCusps.Eisenstein.eisensteinSeries 0 chi4)).coeff 0 = 0 := by
  have hχ : chi4 ≠ 1 := by
    intro h
    have h' := chi4_odd
    rw [h, MulChar.one_apply isUnit_one.neg] at h'
    norm_num at h'
  eisenstein_coeff [hχ]
example : (qExpansion 1 (WeightTwoCusps.Eisenstein.eisensteinSeries 1 chi4)).coeff 5 = 2 := by
  eisenstein_coeff [chi4_odd, chi4Table.apply_nat, chi4Table]
example : (qExpansion 1 (WeightTwoCusps.Eisenstein.eisensteinSeries (-2) chi4)).coeff 1 = 0 := by
  eisenstein_coeff
example : (qExpansion 1 (WeightTwoCusps.Eisenstein.eisensteinSeries 3 unitChar)).coeff 1 = 0 := by
  eisenstein_coeff

-- A large prime index exercises prime-factor evaluation.
example : DirichletCharacter.twistedDivisorSum 3 unitChar unitChar 65537 =
    1 + (65537 : ℂ) ^ 3 := by eisenstein_coeff

-- Lookup must reject an out-of-range access and an incorrect expected coefficient.
example : True := by
  fail_if_success
    have : (qExpansion 1 (series 3 unitChar chi4 1 weightThreeParity)).coeff 6 = 0 := by
      eisenstein_coeff using chi4Prefix
  fail_if_success
    have : (qExpansion 1 ModularForm.E₄).coeff 1 = 241 := by eisenstein_coeff
  fail_if_success
    have : first_coeffs 7 (series 3 unitChar chi4 1 weightThreeParity) =
        [0, 1, 1, -8, 1, 26, -8] := by
      eisenstein_coeff extending chi4Prefix [chi4Table.apply_nat, chi4Table]
  trivial

section Products

open WeightTwoCusps.Eisenstein.Tactic

-- E₄ E₆ = E₁₀ in Mathlib's normalization.
private theorem e4e6Prefix : first_coeffs 4 (ModularForm.E₄.mul ModularForm.E₆) =
    [1, -264, -135432, -5196576] := by eisenstein_coeff

example : (qExpansion 1 (fun z ↦ ModularForm.E₄ z * ModularForm.E₆ z)).coeff 2 =
    -135432 := by eisenstein_coeff

example : first_coeffs 5 (ModularForm.E₄.mul ModularForm.E₆) =
    [1, -264, -135432, -5196576, -69341448] := by eisenstein_coeff extending e4e6Prefix

example : first_coeffs 3 (ModularForm.E₄.pow 2) = [1, 480, 61920] := by eisenstein_coeff

example : (qExpansion 1 ((ModularForm.E₄.mul ModularForm.E₄).mul ModularForm.E₆)).coeff 2 =
    -196632 := by eisenstein_coeff

example : first_coeffs 0 (ModularForm.E₄.mul ModularForm.E₆) = [] := by eisenstein_coeff

-- One stored quadratic-character prefix serves both operands, including the constant term.
attribute [local eisenstein_cache] chi4Prefix

example : first_coeffs 5 ((series 3 unitChar chi4 1 weightThreeParity) ^ 2) =
    [1/16, -1/2, 1/2, 6, -31/2] := by eisenstein_coeff

example : first_coeffs 4 (series 3 unitChar chi4 1 weightThreeParity *
    series 3 unitChar chi4 2 weightThreeParity) = [1/16, -1/4, -1/2, 3] := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table]

example : (qExpansion 1 (fun z ↦ correctedE2 54 z * ModularForm.E₄ z)).coeff 0 =
    -53 := by eisenstein_coeff

example : (qExpansion 1 (productColumn 8 1 (productFactor 4 unitChar unitChar 1)
    (productFactor 4 unitChar unitChar 1))).coeff 1 = 1/120 := by eisenstein_coeff

example (ψ : DirichletCharacter ℂ 5) (h2 : ψ (2 : ℕ) = Complex.I)
    (hp : ψ (-1) * unitChar (-1) = (-1 : ℂ) ^ (3 : ℕ)) :
    (qExpansion 1 ((series 3 ψ unitChar 1 hp) ^ 2)).coeff 3 = 8 + 2 * Complex.I := by
  eisenstein_coeff [h2]

example (f g : ℍ → ℂ) (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (a : first_coeffs 4 f = [1, Complex.I, -1, 0])
    (b : first_coeffs 3 g = [1, Complex.I, -1]) :
    first_coeffs 3 (f * g) = [1, 2 * Complex.I, -3] := by
  eisenstein_coeff using a, b

-- For abstract factors the only available data are the old table and the missing entry.
example (f g : ℍ → ℂ) (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (a : first_coeffs 2 f = [2, 3]) (b : first_coeffs 3 g = [4, 5, 6])
    (h2 : (qExpansion 1 f).coeff 2 = 7) :
    first_coeffs 3 (f * g) = [8, 22, 55] := by
  eisenstein_coeff [h2]

example (f g : ℍ → ℂ) (h : first_coeffs 3 (f * g) = [2, 4, 8]) :
    (qExpansion 1 (f * g)).coeff 2 = 8 := by eisenstein_coeff

example (f g : ℍ → ℂ) (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (tables : first_coeffs 4 f = [2, 3, 7, 8] ∧ first_coeffs 4 g = [4, 5, 6, 7]) :
    first_coeffs 3 (f * g) = [8, 22, 55] := by
  eisenstein_coeff using tables.1, tables.2

example (f g : ℍ → ℂ) (hf : AnalyticAtInfty f) (hg : AnalyticAtInfty g)
    (x y z u v w : ℂ) (a : first_coeffs 3 f = [x, y, z]) (b : first_coeffs 3 g = [u, v, w]) :
    first_coeffs 3 (f * g) = [u * x, v * x + u * y, w * x + v * y + u * z] := by
  eisenstein_coeff

example : True := by
  fail_if_success
    have : (qExpansion 1 (ModularForm.E₄.mul ModularForm.E₆)).coeff 2 = -135431 := by
      eisenstein_coeff
  trivial

end Products
