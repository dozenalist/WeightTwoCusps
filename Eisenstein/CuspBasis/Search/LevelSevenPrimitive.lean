module

public import Eisenstein.CuspBasis.Search.LevelSevenTables
import all Eisenstein.CuspBasis.Search.Characters

/-! The primitive-character tables used by the public selector at level seven. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

def insertSevenTables (one : Character) (f : Nat → Character) : Tables :=
  ({} : Tables) |>.insert (1,1) one |>.insert (7,1) (f 1) |>.insert (7,2) (f 2)
    |>.insert (7,3) (f 3) |>.insert (7,4) (f 4) |>.insert (7,5) (f 5) |>.insert (7,6) (f 6)

def sevenPrimitiveTables : Tables :=
  insertSevenTables levelOneCharacter (fun a => levelSevenTables[a-1]!)

def sevenPrimitiveLabel (j : Fin 6) : Label :=
  if j.val = 0 then (1,1) else (7,j.val+1)

theorem sevenTables_one : sevenPrimitiveTables[(1,1)]! = levelOneCharacter := by
  simp only [sevenPrimitiveTables, insertSevenTables, Std.HashMap.getElem!_insert]
  decide +kernel

theorem sevenTables_at (j : Fin 6) :
    sevenPrimitiveTables[(7, j.val + 1)]! = levelSevenTables[j.val]! := by
  fin_cases j <;>
    simp only [sevenPrimitiveTables, insertSevenTables, Std.HashMap.getElem!_insert] <;> rfl

theorem sevenPrimitiveEntry (j : Fin 6) :
    TableEntry (sevenPrimitiveLabel j) sevenPrimitiveTables[sevenPrimitiveLabel j]! ∧
      PrimitiveKernel (sevenPrimitiveLabel j) sevenPrimitiveTables[sevenPrimitiveLabel j]! := by
  unfold sevenPrimitiveLabel
  split
  · rw [sevenTables_one]
    exact ⟨⟨levelOneCharacter_laws, by decide, by simp⟩, by simp [PrimitiveKernel]⟩
  · rw [sevenTables_at]
    refine ⟨⟨lookupTarget_laws (lookupTarget_seven j), by exact Nat.zero_lt_succ 6, by simp⟩, ?_⟩
    fin_cases j <;> first | contradiction | decide +kernel

def sevenIndices : Array (Fin 6) := #[0, 1, 2, 3, 4, 5]

def sevenInduced : Array InducedCharacter :=
  sevenIndices.map fun j => ⟨levelSevenTables[j.val]!, sevenPrimitiveLabel j⟩

def sevenPrimitiveCatalogue : PrimitiveCatalogue :=
  ⟨sevenPrimitiveTables, sevenIndices.map fun j =>
    ⟨⟨levelSevenTables[j.val]!, sevenPrimitiveLabel j⟩, sevenPrimitiveEntry j⟩⟩

theorem sevenPrimitiveCatalogue_induced :
    sevenPrimitiveCatalogue.induced.map Subtype.val = sevenInduced := by
  simp only [sevenPrimitiveCatalogue, sevenInduced, Array.map_map]
  rfl

end WeightTwoCusps.Eisenstein.CuspBasis.Search
