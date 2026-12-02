import Eisenstein.Tactic.Coefficient
import Mathlib.NumberTheory.LegendreSymbol.ZModChar

/-! Run with `lake env lean Eisenstein/scripts/BenchmarkProducts.lean` after building Eisenstein. -/

open Lean Meta Elab Term Qq
open WeightTwoCusps UpperHalfPlane

set_option Elab.async false

-- Generate the expected literals independently from the level-one divisor-sum formula.
private def referenceSigma (e n : Nat) : Nat := Id.run do
  let mut total := 0
  for d in [1:n + 1] do
    if n % d == 0 then total := total + d ^ e
  return total

local elab "levelOneTable%" k:num : term => do
  let weight := k.getNat
  let scale : Int ← match weight with
    | 4 => pure 240
    | 6 => pure (-504)
    | 8 => pure 480
    | 10 => pure (-264)
    | _ => throwError "missing normalization for weight {weight}"
  let entries ← (List.range 100).mapM fun n ↦ do
    let z : Int := if n == 0 then 1 else scale * referenceSigma (weight - 1) n
    let v : Q(ℂ) ← mkNumeral q(ℂ) z.natAbs
    return if z < 0 then q(-$v) else v
  mkListLit q(ℂ) entries

private noncomputable def values4 : List ℂ := levelOneTable% 4
private noncomputable def values6 : List ℂ := levelOneTable% 6
private noncomputable def values8 : List ℂ := levelOneTable% 8
private noncomputable def values10 : List ℂ := levelOneTable% 10

#time theorem productFresh100 :
    first_coeffs 100 (ModularForm.E₄.mul ModularForm.E₆) = values10 := by eisenstein_coeff

#time theorem e4Table100 : first_coeffs 100 ModularForm.E₄ = values4 := by eisenstein_coeff
#time theorem e6Table100 : first_coeffs 100 ModularForm.E₆ = values6 := by eisenstein_coeff

#time theorem productCached100 :
    first_coeffs 100 (ModularForm.E₄.mul ModularForm.E₆) = values10 := by
  eisenstein_coeff using e4Table100, e6Table100

attribute [local eisenstein_cache] e4Table100 e6Table100

#time theorem squareCached100 : first_coeffs 100 (ModularForm.E₄.pow 2) = values8 := by
  eisenstein_coeff

#time theorem productCachedDegree99 :
    (qExpansion 1 (ModularForm.E₄.mul ModularForm.E₆)).coeff 99 = -241180806692345709024 := by
  eisenstein_coeff

attribute [local eisenstein_cache] productCached100

#time theorem productLookup99 :
    (qExpansion 1 (ModularForm.E₄.mul ModularForm.E₆)).coeff 99 = -241180806692345709024 := by
  eisenstein_coeff

#print axioms productCached100

section Quadratic

open WeightTwoCusps.Eisenstein

private noncomputable abbrev unitChar := (1 : DirichletCharacter ℂ 1)
private noncomputable abbrev chi4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private noncomputable def chi4Table : CharacterTable chi4 where
  values := ![0, 1, 0, -1]
  correct i := by
    fin_cases i <;> norm_num [chi4, MulChar.ringHomComp_apply, ZMod.χ₄_nat_eq_if_mod_four]

private theorem parity : unitChar (-1) * chi4 (-1) = (-1 : ℂ) ^ (3 : ℕ) := by
  rw [MulChar.one_apply isUnit_one.neg]
  change 1 * ((-1 : ℤ) : ℂ) = _
  norm_num

-- Four times the weight-three coefficient, including its constant -1/4.
private def referenceChi4 (n : Nat) : Int := Id.run do
  if n == 0 then return -1
  let mut sum : Int := 0
  for d in [1:n + 1] do
    if n % d == 0 then
      let character : Int := match d % 4 with | 1 => 1 | 3 => -1 | _ => 0
      sum := sum + 4 * character * (d ^ 2 : Nat)
  return sum

local elab "quadraticTable%" exponent:num : term => do
  let a := (Array.range 100).map referenceChi4
  let square := exponent.getNat == 2
  let entries ← (List.range 100).mapM fun n ↦ do
    let z := if square then ((List.range (n + 1)).map fun i ↦ a[i]! * a[n-i]!).sum else a[n]!
    let r := mkRat z (if square then 16 else 4)
    let x : Q(ℂ) ← mkNumeral q(ℂ) r.num.natAbs
    let d : Q(ℂ) ← mkNumeral q(ℂ) r.den
    have v : Q(ℂ) := if r.den == 1 then x else q($x / $d)
    return if r < 0 then q(-$v) else v
  mkListLit q(ℂ) entries

private noncomputable def chi4Values : List ℂ := quadraticTable% 1
private noncomputable def chi4SquareValues : List ℂ := quadraticTable% 2

#time theorem chi4Table100 : first_coeffs 100 (series 3 unitChar chi4 1 parity) = chi4Values := by
  eisenstein_coeff [chi4Table.apply_nat, chi4Table, chi4Values]

attribute [local eisenstein_cache] chi4Table100

#time theorem chi4Square100 :
    first_coeffs 100 ((series 3 unitChar chi4 1 parity) ^ 2) = chi4SquareValues := by
  eisenstein_coeff

end Quadratic
