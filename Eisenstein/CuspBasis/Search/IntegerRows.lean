module

public import Eisenstein.CuspBasis.Search.RowWindow

/-! Clear denominators once per sparse row before checking its Fourier sums. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def singleRat (a : ℚ) : Poly := if a = 0 then [] else [a]

private theorem addMul_single (f : ValueField) (x s y : ℚ) :
    addVal (singleRat x) (f.mul (singleRat s) (singleRat y)) = singleRat (x + s*y) := by
  by_cases hs : s = 0 <;> by_cases hy : y = 0 <;> by_cases hx : x = 0 <;>
    simp [singleRat, hs, hy, hx, ValueField.mul, addVal, Poly.trim, Poly.scale, Poly.add]

def integerRow (den : ℕ) (xs : List ℤ) := xs.map (fun x => singleRat (mkRat x den))

structure IntegerTerm where
  index : ℕ
  scalar : ℚ
  denominator : ℕ
  multiplier : ℤ
  numerators : List ℤ

def IntegerTerm.coordinate (t : IntegerTerm) : ℕ × Poly := (t.index+1, singleRat t.scalar)

def IntegerTerm.Valid (cols : List (List Poly)) (d : ℕ) (t : IntegerTerm) : Prop :=
  cols[t.index]? = some (integerRow t.denominator t.numerators) ∧
    (t.multiplier : ℚ) / d = t.scalar / t.denominator

def IntegerTerm.add (t : IntegerTerm) (xs : List ℤ) :=
  xs.zipWith (fun x y => x + t.multiplier*y) t.numerators

private theorem scaled_add (x y z : ℤ) (d e : ℕ) (s : ℚ) (h : (z : ℚ) / d = s / e) :
    mkRat x d + s * mkRat y e = mkRat (x + z*y) d := by
  simp only [Rat.mkRat_eq_div, Int.cast_add, Int.cast_mul, div_eq_mul_inv] at *
  linear_combination -(y : ℚ) * h

private theorem add_integer (cols : List (List Poly)) (d : ℕ) (t : IntegerTerm)
    (ht : t.Valid cols d) (v : List ℤ) :
    addListTerm (.ofOrder 1) cols t.coordinate (integerRow d v) = integerRow d (t.add v) := by
  obtain ⟨i, s, e, z, ys⟩ := t
  obtain ⟨look, scale⟩ := ht
  change cols[i]? = some (integerRow e ys) at look
  change (z : ℚ) / d = s / e at scale
  simp only [IntegerTerm.coordinate, addListTerm, look, IntegerTerm.add]
  clear look
  induction v generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simpa only [integerRow, List.map_cons, List.zipWith_cons_cons, addMul_single,
        scaled_add x y z d e s scale, List.cons.injEq, true_and] using ih ys

abbrev CheckedTerm (cols : List (List Poly)) (d : ℕ) := {t : IntegerTerm // t.Valid cols d}

def checkedTerm (cols : List (List Poly)) (d i : ℕ) (s : ℚ) (e : ℕ) (z : ℤ)
    (ys : List ℤ) (look : cols[i]? = some (integerRow e ys)) (scale : mkRat z d = s / e) :
    CheckedTerm cols d :=
  ⟨⟨i, s, e, z, ys⟩, look, by simpa only [Rat.mkRat_eq_div] using scale⟩

def integerSum {cols d} (n : ℕ) (ts : List (CheckedTerm cols d)) :=
  ts.foldr (fun t v => t.val.add v) (List.replicate n 0)

def termCoordinates {cols d} (ts : List (CheckedTerm cols d)) :=
  ts.map (fun t => t.val.coordinate)

private theorem integerSum_eq (cols : List (List Poly)) (d n : ℕ) (ts : List (CheckedTerm cols d)) :
    sumListRow (.ofOrder 1) cols n (termCoordinates ts) = integerRow d (integerSum n ts) := by
  induction ts with
  | nil => simp [sumListRow, termCoordinates, integerSum, integerRow, singleRat, Rat.mkRat_eq_div]
  | cons t ts ih =>
    change addListTerm _ _ t.val.coordinate (sumListRow _ _ _ (termCoordinates ts)) =
      integerRow d (t.val.add (integerSum n ts))
    rw [ih, add_integer _ _ _ t.property]

structure CheckedRow (cols : List (List Poly)) (n : ℕ) where
  coordinates : Coordinates
  values : List Poly
  correct : (sumListRow (.ofOrder 1) cols n coordinates.toList).take n = values

def checkedIntegerRow (cols : List (List Poly)) (d n : ℕ) (ts : List (CheckedTerm cols d))
    (xs : Coordinates) (values : List Poly) (nums : List ℤ)
    (coords : termCoordinates ts = xs.toList) (sum : integerSum n ts = nums)
    (row : (integerRow d nums).take n = values) : CheckedRow cols n :=
  ⟨xs, values, by rw [← coords, integerSum_eq, sum, row]⟩

theorem sumListRows_checked (cols : List (List Poly)) (b : BasisData) (degree : ℕ)
    (rs : List (CheckedRow cols (degree + 1))) {rows : Array Column}
    (input : rs.map (·.coordinates) = b.coordinates.toList)
    (output : (rs.map (fun r => r.values.toArray)).toArray = rows) :
    sumListRows cols b degree = rows := by
  rw [sumListRows, ← input, List.map_map, ← output]
  congr 1
  apply List.map_congr_left
  intro r _
  exact congrArg List.toArray r.correct

end WeightTwoCusps.Eisenstein.CuspBasis.Search
