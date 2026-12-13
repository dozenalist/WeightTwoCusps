module

public import Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search

/-! Structural evaluation of the sparse sums against already certified product windows. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def addListTerm (f : ValueField) (cols : List (List Poly)) (t : ℕ × Poly) (v : List Poly) :=
  match t.1 with
  | 0 => v
  | i+1 => match cols[i]? with
    | none => v
    | some c => v.zipWith (fun x y => addVal x (f.mul t.2 y)) c

private theorem addListTerm_eq (f : ValueField) (cols : Array Column) (t : ℕ × Poly) (v : Column) :
    addListTerm f (cols.toList.map Array.toList) t v.toList = (addTerm f cols v t).toList := by
  obtain ⟨i, s⟩ := t
  cases i with
  | zero => rfl
  | succ i => cases h : cols[i]? <;> simp [addListTerm, addTerm, h]

def sumListRow (f : ValueField) (cols : List (List Poly)) (n : ℕ) (xs : List (ℕ × Poly)) :=
  xs.foldr (addListTerm f cols) (List.replicate n [])

private theorem sumListRow_eq (f : ValueField) (cols : Array Column) (n : ℕ) (xs : Coordinates) :
    sumListRow f (cols.toList.map Array.toList) n xs.toList =
      (coordinatePrefix f n cols xs).toList := by
  rw [coordinatePrefix, ← Array.foldr_toList]
  unfold sumListRow
  generalize xs.toList = ts
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.foldr_cons, ih, addListTerm_eq]

def listWindows (read : LevelOneReader) (b : BasisData) (degree : ℕ) :=
  b.products.toList.map (fun c => (read c degree 1).val.toList)

def sumListRows (cols : List (List Poly)) (b : BasisData) (degree : ℕ) : Array Column :=
  (b.coordinates.toList.map fun xs =>
    ((sumListRow (.ofOrder 1) cols (degree+1) xs.toList).take (degree+1)).toArray).toArray

theorem expandedLevelOne_eq_lists (read : LevelOneReader) (b : BasisData) (degree : ℕ) :
    expandedLevelOne read b degree = sumListRows (listWindows read b degree) b degree := by
  let cols := b.products.map (fun c => (read c degree 1).val)
  have hc : listWindows read b degree = cols.toList.map Array.toList := by
    simp [listWindows, cols, List.map_map, Function.comp_def]
  apply Array.toList_inj.mp
  simp only [expandedLevelOne, levelOneRows, sumListRows, hc, Array.toList_map, List.map_map,
    List.toList_toArray, Function.comp_def, sumListRow_eq]
  apply List.map_congr_left
  intro xs _
  apply Array.toList_inj.mp
  simp [cols, Array.toList_extract, List.extract_eq_take_drop]
  rfl

theorem expandedLevelOne_of_lists (read : LevelOneReader) (b : BasisData) (degree : ℕ)
    {cols rows} (hw : listWindows read b degree = cols) (hs : sumListRows cols b degree = rows) :
    expandedLevelOne read b degree = rows := by
  rw [expandedLevelOne_eq_lists, hw, hs]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
