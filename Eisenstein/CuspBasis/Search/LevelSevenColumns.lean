module

public import Eisenstein.CuspBasis.Search.StageCertificate
public import Eisenstein.CuspBasis.Search.LevelSevenTables
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.SieveWindow
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Convolution
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.CyclotomicPrefix
import all Eisenstein.CuspBasis.ProductData
import all Eisenstein.Tactic.ProductCoefficient
import all Init.Data.Nat.Fold

/-! # The ordinary and split-Hecke columns for the cubic character at level seven -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour

def product7 (w a b t v e f s : ℕ) : ProductColumn :=
  let label (j : Nat) := if j = 1 then (1, 1) else (7, j)
  ⟨1, ⟨w, label a, label b, t⟩, ⟨v, label e, label f, s⟩⟩

def p1 : ProductColumn := product7 2 1 1 7 2 1 2 1
def p2 : ProductColumn := product7 2 1 1 7 2 2 1 1
def p3 : ProductColumn := product7 1 1 3 1 3 1 3 1
def p4 : ProductColumn := product7 1 1 3 1 3 3 1 1
def p5 : ProductColumn := product7 2 1 4 1 2 1 4 1

def terms := #[p1, p2, p3, p4, p5, product7 2 1 4 1 2 4 1 1, product7 2 4 1 1 2 4 1 1,
  product7 1 1 5 1 3 1 6 1, product7 1 1 5 1 3 6 1 1,
  product7 1 1 6 1 3 1 5 1, product7 1 1 6 1 3 5 1 1]

def ord1 : Column := #[[], [1/4], [3/2, -1/4]]
def ord2 : Column := #[[-3/28, 1/28], [-5/28, 1/7], [-1/28, -1/14]]
def ord3 : Column := #[[], [1/7, 2/7], [8/7, 9/7]]
def ord4 : Column := #[[2/7, -3/7], [1/7, -5/7], [3/7, -1/7]]
def ord5 : Column := #[[], [], [1]]
def hecke1 : Column := #[[], [10039/2, -462], [39665, -16507/2]]

/-- Reference values for the five ordinary and single split-Hecke queries which this
rank-one search needs. -/
theorem columns (ts : Tables)
    (principal : ts[(1, 1)]! = levelOneCharacter)
    (two : ts[(7, 2)]! = levelSevenTables[1]!) (three : ts[(7, 3)]! = levelSevenTables[2]!)
    (four : ts[(7, 4)]! = levelSevenTables[3]!) :
    let col := columnReference (.ofOrder 6 ts)
    ord1 = col p1 2 1 ∧ ord2 = col p2 2 1 ∧ ord3 = col p3 2 1 ∧ ord4 = col p4 2 1 ∧
      ord5 = col p5 2 1 ∧ hecke1 = col p1 2 29 := by
  dsimp only
  simp only [columnReference_eq_fromCharacters, p1, p2, p3, p4, p5, product7,
    Nat.reduceEqDiff, ↓reduceIte, principal, two, three, four]
  decide +kernel

end WeightTwoCusps.Eisenstein.CuspBasis.Search.SevenFour
