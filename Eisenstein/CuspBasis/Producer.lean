module

public meta import Determinant.Tactic.Bridge
public meta import Lean.Util.Path

/-! # Data-only interface to the on-demand PARI search -/

public meta section
open Lean
namespace WeightTwoCusps.Eisenstein.CuspBasis

structure CharacterData where
  level : Nat
  conrey : Nat
  order : Nat
  exponents : Array Int
  deriving FromJson, Inhabited

abbrev Label := Nat × Nat
structure Factor where
  weight : Nat
  alpha : Label
  beta : Label
  dilation : Nat
  deriving Inhabited, BEq

def label (j : Json) : Except String Label := do
  let #[f,a] ← j.getArr? | throw "invalid character descriptor"
  return (← f.getNat?, ← a.getNat?)

instance : FromJson Factor where
  fromJson? j := do
    let #[w,a,b,t] ← j.getArr? | throw "invalid Eisenstein factor descriptor"
    return ⟨← w.getNat?, ← label a, ← label b, ← t.getNat?⟩

structure Product where
  left : Factor
  right : Factor
  deriving Inhabited

instance : FromJson Product where
  fromJson? j := do
    let #[p,l,r] ← j.getArr? | throw "invalid product descriptor"
    unless (← p.getNat?) == 1 do throw "expected an ordinary product"
    return ⟨← fromJson? l, ← fromJson? r⟩

/-- Coefficients of a polynomial in the specified primitive root. -/
structure Scalar where
  coeffs : Array Rat
  deriving Inhabited

instance : FromJson Scalar where
  fromJson? j := do
    let coeffs ← (← j.getArr?).mapM fun p ↦ do
      let #[x,y] ← p.getArr? | throw "invalid rational coordinate"
      let some a := (← x.getStr?).toInt? | throw "invalid numerator"
      let some b := (← y.getStr?).toNat? | throw "invalid denominator"
      if h : b = 0 then throw "zero denominator"
      else return Rat.normalize a b h
    return ⟨coeffs⟩

structure Response where
  version : Nat
  level : Nat
  weight : Nat
  conrey : Nat
  dimension : Nat
  field_order : Nat
  sturm_bound : Nat
  upper_triangular : Nat
  integral : Nat
  count : Nat
  products : Array Product
  coordinates : Array (Array (Nat × Scalar))
  characters : Array CharacterData
  pivot_rows : Array Nat
  pivot_inverse : Array (Array Scalar)
  pivot_coeffs : Array (Array Scalar)
  prefixes : Array (Array Scalar)
  factor_denominators : Array (String × String)
  factor_constant_numerators : Array (String × String)
  integral_multipliers : Array (Array (Nat × String))
  square_products : Array Product
  square_coordinates : Array (Array (Nat × Scalar))
  root_lower : Array Int
  root_num : Array Nat
  root_den : Array Nat
  deriving FromJson

def request (N w a : Nat) (expected : Option Nat) (upper integral : Bool) : CoreM Response := do
  let paths := (← getSrcSearchPath) ++ [← IO.Process.getCurrentDir]
  let source ← findLean paths `Eisenstein.CuspBasis.Producer
  let some root := source.parent >>= System.FilePath.parent >>= System.FilePath.parent
    | throwError "cusp_basis: could not find the package containing the PARI scripts"
  let root ← IO.FS.realPath root
  let script := "Eisenstein/scripts/cusp_basis/"
  let (cmd,args) := if System.Platform.isWindows then
    ("powershell.exe", #["-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script ++ "Invoke-Pari.ps1"])
    else ("gp", #["-fq", "-s", "256M", script ++ "request.gp"])
  let input := String.intercalate "\n" ([N,w,a,upper.toNat,integral.toNat,100].map toString) ++ "\n"
  let output ← Determinant.Tactic.runProducer
    { executable := cmd, arguments := args, workingDirectory := root.toString, timeoutMs := 120000 } input
  if output.exitCode != 0 then throwError "cusp_basis: PARI search failed\n{output.stderr}{output.stdout}"
  let .ok json := Json.parse output.stdout | throwError "cusp_basis: expected a JSON certificate from PARI"
  let r : Response ← ofExcept (fromJson? json)
  unless r.version == 1 && (r.level,r.weight,r.conrey) == (N,w,a) &&
      r.upper_triangular == upper.toNat && r.integral == integral.toNat && r.count == 100 do
    throwError "cusp_basis: response does not match the request"
  if let some d := expected then
    unless r.dimension == d do
      throwError "cusp_basis: the goal has Fin {d}, but PARI computed dimension {r.dimension}"
  let d := r.dimension
  unless r.field_order > 0 && r.coordinates.size == d && r.pivot_rows.size == d &&
      r.pivot_rows.all (fun p ↦ 0 < p && p ≤ r.sturm_bound) &&
      r.pivot_inverse.size == d && r.pivot_inverse.all (·.size == d) &&
      r.pivot_coeffs.size == d && r.pivot_coeffs.all (·.size == d) &&
      r.prefixes.size == d && r.prefixes.all (·.size == 100) do
    throwError "cusp_basis: incorrect dimensions in certificate"
  if integral && (r.integral_multipliers.size != d ||
      r.factor_denominators.size != r.products.size || r.factor_constant_numerators.size != r.products.size) then
    throwError "cusp_basis: incomplete all-degree denominator witnesses"
  unless r.square_products.isEmpty && r.square_coordinates.isEmpty ||
      r.square_coordinates.size == d && r.square_coordinates.all (fun col ↦
        col.all fun (i, _) ↦ 0 < i && i ≤ r.square_products.size) do
    throwError "cusp_basis: invalid square certificate"
  return r

end WeightTwoCusps.Eisenstein.CuspBasis
