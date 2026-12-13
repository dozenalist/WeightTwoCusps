module

public import Eisenstein.CuspBasis.CyclotomicPrefix
public import TauCeti.RingTheory.Polynomial.Cyclotomic.Computable

/-! # Exact column reduction in the character field -/

-- The public reflection interface reduces the echelon operations in the kernel.
@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

abbrev Column := Array Poly

/-- An index array with a list representation available to the kernel across modules. -/
def columnIndices (n : ℕ) : Array ℕ := (List.range n).toArray

@[simp] theorem columnIndices_eq_range (n : ℕ) : columnIndices n = Array.range n := by
  apply Array.ext <;> simp [columnIndices, Array.getElem_range]

def indexWindow {α : Type*} (n : ℕ) (f : Nat → α) := ((List.range n).map f).toArray

@[simp] theorem indexWindow_eq {α : Type*} (n : ℕ) (f : Nat → α) :
    indexWindow n f = (Array.range n).map f := by
  apply Array.ext <;> simp [indexWindow, Array.getElem_range]

/-- The relation `X^r = lower(X)` for the positive primitive root.
All scalars in the search have degree less than `r` and no trailing zeros. -/
structure ValueField where
  order : Nat
  lower : Poly
  deriving Inhabited

def ValueField.ofOrder (m : Nat) : ValueField :=
  ⟨m, (TauCeti.cyclotomicCoeffs m).tail.reverse.map (fun c : ℤ => -(c : ℚ))⟩

def addVal (x y : Poly) : Poly := Poly.trim (Poly.add x y)

def ValueField.mul (f : ValueField) (x y : Poly) : Poly :=
  match x, y with
  | [], _ | _, [] => []
  | [a], b | b, [a] => Poly.scale a b
  | _, _ => Poly.trim (Poly.reduce f.lower (Poly.mul x y))

def ValueField.rootPowers (f : ValueField) (count : Nat) : Array Poly × Poly :=
  count.fold (fun _ _ (roots, x) => (roots.push x, Poly.trim (Poly.reduce f.lower (0 :: x))))
    (#[], [1])

def ValueField.roots (f : ValueField) : Array Poly := (f.rootPowers f.order).1

/-- Extended Euclid in ℚ[X]. Synthetic division takes its monic divisor in
descending order. The Bézout coefficient of the input is tracked modulo Φ. -/
def ValueField.inverse (f : ValueField) (x : Poly) : Except String Poly := do
  if let [c] := x then return Poly.scale (1 / c) [1]
  let mut a := f.lower.map Neg.neg ++ [1]
  let mut b := x
  let mut u : Poly := []
  let mut v : Poly := [1]
  for _ in [:f.lower.length + 1] do
    match b.reverse with
    | [] => break
    | [c] => return Poly.scale (1 / c) v
    | c :: tail =>
      let (quot, rem) := TauCeti.Polynomial.divModByMonicList (tail.map (· / c)) a.reverse
      let q := Poly.scale (-(1 / c)) (Poly.trim quot.reverse)
      let next := addVal u (f.mul q v)
      a := b
      b := Poly.trim rem.reverse
      u := v
      v := next
  throw s!"noninvertible pivot {x} in the field of order {f.order}"

structure Pivot where
  index : Nat
  row : Column
  deriving Inhabited

abbrev Echelon := Array Pivot

def eliminate (f : ValueField) (v : Column) (p : Pivot) : Column :=
  let c := Poly.scale (-1) v[p.index]!
  if c.isEmpty then v else v.zipWith (fun x y => addVal x (f.mul c y)) p.row

def residual (f : ValueField) (rows : Echelon) (column : Column) : Column :=
  rows.foldl (eliminate f) column

/-- Elimination preserves the old pivot indices. A single insertion orders an
echelon with distinct pivots. Retain the general sort for arbitrary input rows. -/
def insertByIndex (p : Pivot) : List Pivot → List Pivot
  | [] => [p]
  | x :: xs => if p.index < x.index then p :: x :: xs else x :: insertByIndex p xs

@[simp] theorem mem_insertByIndex (x p : Pivot) (xs : List Pivot) :
    x ∈ insertByIndex p xs ↔ x = p ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertByIndex]
  | cons y ys ih => by_cases h : p.index < y.index <;> simp [insertByIndex, h, ih, or_left_comm]

def orderPivots (rows : Echelon) (p : Pivot) : Echelon :=
  let ordered := insertByIndex p rows.toList
  if (ordered.zip ordered.tail).all (fun (a,b) => a.index < b.index) then ordered.toArray
  else (rows.push p).qsort (fun a b => a.index < b.index)

/-- Pivot only in the Fourier degrees `0, …, height-1`. Carry any appended
coordinates through exactly the same operations. Rows stay in reduced form. -/
def insertColumn (f : ValueField) (height : Nat) (rows : Echelon) (column : Column) :
    Except String Echelon := do
  let v := rows.foldl (eliminate f) column
  let some i := (v.extract 0 height).findIdx? (!·.isEmpty) | return rows
  let inv ← f.inverse v[i]!
  let p := ⟨i, v.map (f.mul inv)⟩
  let cleared := rows.map fun r => {r with row := eliminate f r.row p}
  return orderPivots cleared p

/-- A row obtained from source columns by the successful insertions of the executable. -/
inductive Generated (f : ValueField) (height : ℕ) (source : Column → Prop) : Column → Prop where
  | input {v} : source v → Generated f height source v
  | insert {rows out : Echelon} {v} (hv : Generated f height source v)
      (hr : ∀ r ∈ rows, Generated f height source r.row)
      (ok : insertColumn f height rows v = .ok out) (r : Pivot) (mem : r ∈ out) :
      Generated f height source r.row

theorem Generated.mono {f h A B v} (hv : Generated f h A v) (inc : ∀ v, A v → B v) :
    Generated f h B v := by
  induction hv with
  | input hs => exact .input (inc _ hs)
  | insert _ _ ok r hr iv ir => exact .insert iv ir ok r hr

/-- The rows of the augmented product matrix, in the order used by the solver. -/
def augmentedColumn (cols : Array Column) (i : Fin cols.size) : Column :=
  cols[i] ++ (Array.replicate cols.size ([] : Poly)).set! i.val [1]

def augmentedRows (f : ValueField) (height : Nat) (cols : Array Column) :
    Except String {rs : Echelon // ∀ r ∈ rs,
      Generated f height (fun v => ∃ i, v = augmentedColumn cols i) r.row} := do
  let mut rows : {rs : Echelon // ∀ r ∈ rs,
      Generated f height (fun v => ∃ i, v = augmentedColumn cols i) r.row} :=
    ⟨#[], by simp⟩
  for idx in List.finRange cols.size do
    match h : insertColumn f height rows.val (augmentedColumn cols idx) with
    | .error e => throw e
    | .ok rs => rows := ⟨rs, fun r hr => .insert (.input ⟨idx, rfl⟩) rows.property h r hr⟩
  return rows

/-- Row-reduce `[Pᵀ | I]` to retain the original product coordinates. -/
def coordinateRows (f : ValueField) (height : Nat) (columns : Array Column) :
    Except String Echelon := Subtype.val <$> augmentedRows f height columns

theorem coordinateRows_generated {f h cols rows} (ok : coordinateRows f h cols = .ok rows) :
    ∀ r ∈ rows, Generated f h (fun v => ∃ i, v = augmentedColumn cols i) r.row := by
  cases e : augmentedRows f h cols with
  | error => simp [coordinateRows, e, Functor.map, Except.map] at ok
  | ok rs =>
    simp only [coordinateRows, e, Functor.map, Except.map, Except.ok.injEq] at ok
    exact ok ▸ rs.property

/-- Solve against every Fourier degree, including the constant. -/
def solveColumn (f : ValueField) (rows : Echelon) (width : Nat) (target : Column) :
    Option Column := Id.run do
  let reduced := rows.foldl (eliminate f) (target ++ Array.replicate width [])
  if (reduced.extract 0 target.size).any (!·.isEmpty) then return none
  return some ((reduced.extract target.size reduced.size).map (Poly.scale (-1)))

end WeightTwoCusps.Eisenstein.CuspBasis.Search
