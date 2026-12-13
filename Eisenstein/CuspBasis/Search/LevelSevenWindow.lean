module

public import Eisenstein.CuspBasis.Search.LevelSevenColumns
public import Eisenstein.CuspBasis.Search.LevelSevenPrimitiveOutput
public import Eisenstein.CuspBasis.Search.ReferenceWindow
public import Eisenstein.CuspBasis.SelectedWindow
public import Eisenstein.CuspBasis.Search.RowWindow
import all Eisenstein.CuspBasis.Search.RowWindow
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.CheckedReduction

/-! The selected weight-four cubic form and its Fourier coordinates. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

def data : BasisData :=
  ⟨7,4,2,2,6,#[p1,p2,p5],#[#[(1,[4]),(3,[-8,3])]],#[1]⟩

private def index : Fin data.coordinates.size := ⟨0, Nat.zero_lt_one⟩

def windows (d : ℕ) : List (List Poly) :=
  let u := levelOneCharacter
  let t := levelSevenTables[1]!
  let f := levelSevenTables[3]!
  [(columnFromCharacters 6 p1 d 1 u u u t).toList,
   (columnFromCharacters 6 p2 d 1 u u t u).toList,
   (columnFromCharacters 6 p5 d 1 u f u f).toList]

def referencePolynomials (d : ℕ) : List Poly :=
  (sumListRow (.ofOrder 6) (windows d) (d+1) [(1,[4]),(3,[-8,3])]).take (d+1)

private theorem reference_eq_windows (d : ℕ) :
    (data.products.map (fun c =>
      columnReference (.ofOrder 6 sevenPrimitiveTables) c d 1)).toList.map
      Array.toList = windows d := by
  have two : sevenPrimitiveTables[(7,2)]! = levelSevenTables[1]! := sevenTables_at 1
  have four : sevenPrimitiveTables[(7,4)]! = levelSevenTables[3]! := sevenTables_at 3
  simp only [data, Array.toList_map, List.map_cons, List.map_nil, columnReference_eq_fromCharacters,
    windows, p1, p2, p5, product7, Nat.reduceEqDiff, ↓reduceIte, sevenTables_one, two, four]

private theorem reference_eq_polynomials (d : ℕ) :
    (((referenceRows (.ofOrder data.fieldOrder sevenPrimitiveTables)
      data.products data.coordinates d)[0]!).extract
      0 (d + 1)).toList = referencePolynomials d := by
  let ctx := FourierContext.ofOrder 6 sevenPrimitiveTables
  let cs := data.products.map fun c => columnReference ctx c d 1
  have e : (referenceRows ctx data.products data.coordinates d)[0]! =
      coordinatePrefix ctx.field (d+1) cs #[(1,[4]),(3,[-8,3])] := by
    rw [referenceRows, reflectiveMap]
    rfl
  rw [show FourierContext.ofOrder data.fieldOrder sevenPrimitiveTables = ctx from rfl, e,
    Array.toList_extract, List.extract_eq_take_drop, List.drop_zero, ← sumListRow_eq,
    show cs.toList.map Array.toList = _ from reference_eq_windows d]
  rfl

private theorem selectedPrefix_eq_arithmetic {mode prefer : Bool}
    (run : basis 7 4 2 mode prefer = .ok data) (d : ℕ) :
    selectedPrefix 7 4 2 (some d) mode prefer 0 =
      (referencePolynomials d).map (cyclotomicValue 6) := by
  let _ : NeZero data.fieldOrder := ⟨by decide⟩
  have h := selectedPrefix_eq_reference run lookupTarget_seven_two primitiveCharacters_seven d index
  exact h.trans (congrArg (List.map (cyclotomicValue 6)) (reference_eq_polynomials d))

/-- A request for one coefficient only needs the factors through that degree. -/
def polynomials (d : ℕ) : List Poly :=
  (List.range (d+1)).map fun n => (referencePolynomials n)[n]!

/-- Every prefix of this exact returned record has a hash-free cyclotomic
arithmetic expression, in the positive complex embedding. -/
theorem selectedPrefix_eq_window {mode prefer : Bool}
    (run : basis 7 4 2 mode prefer = .ok data) (d : ℕ) :
    selectedPrefix 7 4 2 (some d) mode prefer 0 = productWindow 7 4 2 0 6 (polynomials d) := by
  let F := data.form (factorCharacters 7 2) index
  have h (n : ℕ) : first_coeffs (n+1) F = (referencePolynomials n).map (cyclotomicValue 6) :=
    (form_prefix_of_basis run (some n) index).trans (selectedPrefix_eq_arithmetic run n)
  refine (form_prefix_of_basis run (some d) index).symm.trans ?_
  change first_coeffs (d+1) F = (polynomials d).map (cyclotomicValue 6)
  simp only [first_coeffs_eq_map_range, polynomials, List.map_map]
  apply List.map_congr_left
  intro n _
  have len := congrArg List.length (h n)
  simp only [first_coeffs_length, List.length_map] at len
  have hn : n < (referencePolynomials n).length := by omega
  have coeff := coeff_of_prefix (h n) n (by omega)
  rw [List.getElem_map, ← getElem!_pos (referencePolynomials n) n hn] at coeff
  exact coeff

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
