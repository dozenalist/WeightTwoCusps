module

public import Eisenstein.CuspBasis.Search.CertifiedOutput
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search

/-! Kernel certificates for the ordered full-level search and its rational rows. -/

@[expose] public noncomputable section
open UpperHalfPlane Module
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

theorem presents_levelOne (χ : DirichletCharacter ℂ 1) :
    levelOneCharacter.Presents χ := by
  obtain rfl := DirichletCharacter.level_one χ
  constructor
  · rfl
  · decide
  · simp [levelOneCharacter, Character.exponent]
  · simp [levelOneCharacter, Character.exponent]

theorem isConrey_levelOne (χ : DirichletCharacter ℂ 1) : IsConrey 1 χ :=
  ⟨_, levelOneCharacter, rfl, presents_levelOne χ⟩

private theorem levelOne_replay {k d degree : ℕ}
    (hk : 2 ≤ k) (hd : d ≠ 0) (size : CharacterDimension.levelOneCuspDim k = d)
    (read : LevelOneReader) :
    basisWithExpansion 1 k 1 (some degree) false true = replayLevelOne k d degree read := by
  refine basisWithExpansion_levelOne hk hd ?_ ?_ read
  · rw [dimension_eq_finrank (presents_levelOne 1) hk, finrank_character_level_one _ _ hk, size]
  · simp [CharacterDimension.indexTerm]

theorem levelOne_selected {k d : ℕ} {b : BasisData}
    (hk : 2 ≤ k) (hd : d ≠ 0) (size : CharacterDimension.levelOneCuspDim k = d)
    (read : LevelOneReader) (selected : selectLevelOne k d read = .ok b) :
    basis 1 k 1 false true = .ok b := by
  apply basisWithExpansion_basis (last := some 0) (rows := expandedLevelOne read b 0)
  rw [levelOne_replay hk hd size read, replayLevelOne, selected]
  rfl

private theorem levelOne_expansion {k d degree : ℕ} {b : BasisData}
    (hk : 2 ≤ k) (hd : d ≠ 0) (size : CharacterDimension.levelOneCuspDim k = d)
    (read : LevelOneReader) (run : basis 1 k 1 false true = .ok b) :
    basisWithExpansion 1 k 1 (some degree) false true =
      .ok (b, expandedLevelOne read b degree) := by
  obtain ⟨rows, eq⟩ := basisWithExpansion_of_basis (last := some degree) run
  rw [levelOne_replay hk hd size read, replayLevelOne] at eq ⊢
  cases h : selectLevelOne k d read <;> simp_all [Except.map]

/-- Search scalars in the rational field have one power-basis coefficient, with
zero represented by the empty polynomial. -/
def rationalColumn (xs : List ℚ) : Column :=
  (xs.map (fun x => if x = 0 then [] else [x])).toArray

private theorem rationalColumn_values (m : ℕ) (xs : List ℚ) :
    (rationalColumn xs).toList.map (coefficientValue m) = xs.map Rat.cast := by
  simp only [rationalColumn, List.toList_toArray, List.map_map]
  apply List.map_congr_left
  intro q _
  by_cases h : q = 0 <;> simp [h, coefficientValue]

/-- The bare declaration only needs the selected sparse data, through the Sturm bound. -/
def levelOneSelectedBasis {k d : ℕ} {b : BasisData}
    (run : basis 1 k 1 false true = .ok b) (size : b.coordinates.size = d) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ 1)) :=
  let cert := basis_ok_of_isConrey (isConrey_levelOne 1) run
  let index := finCongr size
  basisWithEntries (fun j => b.form (factorCharacters 1 1) (index.symm j))
    (cert.choose.reindex index) (fun j => by
      rw [Basis.reindex_apply]
      exact cert.choose_spec (index.symm j))

/-- Position `j` denotes the sparse product expression at position `j` in the native output. -/
theorem levelOneSelectedBasis_apply {k d : ℕ} {b : BasisData}
    (run : basis 1 k 1 false true = .ok b) (size : b.coordinates.size = d) (j : Fin d) :
    ((levelOneSelectedBasis run size j).val : ℍ → ℂ) =
      b.form (factorCharacters 1 1) ((finCongr size).symm j) := by
  unfold levelOneSelectedBasis
  exact basisWithEntries_apply _ _ _ j

theorem levelOne_prefixes {k d degree : ℕ} {b : BasisData} {qs : Array (List ℚ)}
    (hk : 2 ≤ k) (hd : d ≠ 0) (dim : CharacterDimension.levelOneCuspDim k = d)
    (run : basis 1 k 1 false true = .ok b) (size : b.coordinates.size = d)
    (read : LevelOneReader) (rows : expandedLevelOne read b degree = qs.map rationalColumn)
    (count : qs.size = d) (j : Fin d) :
    first_coeffs (degree + 1) (b.form (factorCharacters 1 1) ((finCongr size).symm j)) =
      qs[j.val]!.map Rat.cast := by
  have actual := levelOne_expansion (degree := degree) hk hd dim read run
  rw [rows] at actual
  have h := ((certifiedOutput actual (isConrey_levelOne 1)).choose_spec ((finCongr size).symm j)).2
  have hj : j.val < qs.size := count ▸ j.isLt
  change first_coeffs _ _ = (qs.map rationalColumn)[j.val]!.toList.map _ at h
  simpa only [getElem!_pos, Array.size_map, hj, Array.getElem_map, rationalColumn_values] using h

end WeightTwoCusps.Eisenstein.CuspBasis.Search
