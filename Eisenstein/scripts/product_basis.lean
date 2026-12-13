import Eisenstein.CuspBasis.Search
import Lean.Data.Json

/-! Run from the package root with `lake env lean --run Eisenstein/scripts/product_basis.lean`. -/

open Lean WeightTwoCusps.Eisenstein.CuspBasis
open WeightTwoCusps.Eisenstein.CuspBasis.Search

private def usage :=
  "usage: product_basis.lean LEVEL WEIGHT [CONREY [LAST]] [--ordinary-only]"

private def scalarJson (s : Poly) : Json :=
  toJson (s.map fun c => [toString c.num, toString c.den])

private def factorJson (f : Factor) : Json :=
  .arr #[toJson f.weight, toJson f.alpha, toJson f.beta, toJson f.dilation]

private def productJson (c : ProductColumn) : Json :=
  .arr #[toJson c.prime, factorJson c.factors.left, factorJson c.factors.right]

private def run (args : List String) : Except String Json := do
  let ordinary := args.getLast? == some "--ordinary-only"
  let fields := if ordinary then args.dropLast else args
  let ns ← fields.mapM fun s => do
    let some n := s.toNat? | throw s!"expected a natural number, got '{s}'"
    return n
  let n :: k :: rest := ns | throw usage
  if rest.length > 2 then throw usage
  let (b, expansions) ← basisWithExpansion n k (rest[0]?.getD 1) rest[1]? (!ordinary)
  let columns := b.coordinates.map fun xs =>
    Json.arr (xs.map fun (i, c) => Json.arr #[toJson i, scalarJson c])
  return Json.mkObj [
    ("level", toJson b.level), ("weight", toJson b.weight), ("conrey", toJson b.conrey),
    ("dimension", toJson b.coordinates.size), ("sturm_bound", toJson b.sturmBound),
    ("field_order", toJson b.fieldOrder), ("products", .arr (b.products.map productJson)),
    ("coordinates", .arr columns), ("pivot_rows", toJson b.pivotRows),
    ("prefixes", .arr (expansions.map fun row => .arr (row.map scalarJson)))]

def main (args : List String) : IO UInt32 := do
  if args == ["--help"] then
    IO.println usage
    return 0
  match run args with
  | .ok result => IO.println result.compress; return 0
  | .error message => IO.eprintln message; return 1
