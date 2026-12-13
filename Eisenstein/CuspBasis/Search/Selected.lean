module

public import Eisenstein.CuspBasis.Search.CertifiedOutput
import all Eisenstein.CuspBasis.Search

/-! The ordered data and Fourier rows of the public selector, with empty arrays on error. -/

@[expose] public section
open Module UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- On success this is the original record, including unused products and their encounter order. -/
def selectedData (N k a : ℕ) (allowTranslates preferCertifiable : Bool) : BasisData :=
  (basis N k a allowTranslates preferCertifiable).toOption.getD default

/-- The actual expansion rows in the selector's cyclotomic power basis. -/
def selectedRows (N k a : ℕ) (last : Option ℕ) (allowTranslates preferCertifiable : Bool) :
    Array Column :=
  ((basisWithExpansion N k a last allowTranslates preferCertifiable).toOption.map Prod.snd).getD #[]

/-- Interpret a selected row at the same positive root used to interpret the sparse form. -/
noncomputable def selectedPrefix (N k a : ℕ) (last : Option ℕ)
    (allowTranslates preferCertifiable : Bool) (j : ℕ) : List ℂ :=
  (selectedRows N k a last allowTranslates preferCertifiable)[j]!.toList.map
    (coefficientValue (selectedData N k a allowTranslates preferCertifiable).fieldOrder)

variable {N k a : ℕ} {mode prefer : Bool} {last : Option ℕ}

private theorem selectedExpansion_spec :
    let b := selectedData N k a mode prefer
    let rows := selectedRows N k a last mode prefer
    rows.size = b.coordinates.size ∧ ∀ j : Fin b.coordinates.size, ∃ hm : NeZero b.fieldOrder,
      first_coeffs (last.getD b.sturmBound + 1) (b.form (factorCharacters N a) j) =
        rows[j.val]!.toList.map (@cyclotomicValue b.fieldOrder hm) := by
  have spec := basisWithExpansion_ok N k a last mode prefer
  cases hr : basisWithExpansion N k a last mode prefer with
  | error msg =>
    rw [hr] at spec
    rw [selectedRows, selectedData, hr, spec]
    exact ⟨rfl, fun j => Fin.elim0 j⟩
  | ok pair =>
    obtain ⟨b, rows⟩ := pair
    rw [hr] at spec
    rw [selectedRows, selectedData, hr, spec.1]
    exact spec.2

theorem selectedRows_size :
    (selectedRows N k a last mode prefer).size =
      (selectedData N k a mode prefer).coordinates.size :=
  selectedExpansion_spec.1

/-- At every valid index the sparse expression and the expansion refer to the same form.
This covers all four flag settings and every precision, including the default Sturm bound. -/
theorem selectedData_prefix (last : Option ℕ)
    (j : Fin (selectedData N k a mode prefer).coordinates.size) :
    first_coeffs (last.getD (selectedData N k a mode prefer).sturmBound + 1)
      ((selectedData N k a mode prefer).form (factorCharacters N a) j) =
      selectedPrefix N k a last mode prefer j := by
  obtain ⟨hm, hj⟩ := (selectedExpansion_spec (last := last)).2 j
  let := hm
  rw [selectedPrefix, funext (coefficientValue_eq _)]
  exact hj

/-- Running the evaluator only through the requested degree gives exactly the corresponding
prefix of any longer run. This includes errors and out-of-range row indices. -/
theorem selectedPrefix_take (j d : ℕ) (last : Option ℕ)
    (bound : d ≤ last.getD (selectedData N k a mode prefer).sturmBound) :
    (selectedPrefix N k a last mode prefer j).take (d + 1) =
      selectedPrefix N k a (some d) mode prefer j := by
  by_cases hj : j < (selectedData N k a mode prefer).coordinates.size
  · let i : Fin (selectedData N k a mode prefer).coordinates.size := ⟨j, hj⟩
    rw [← selectedData_prefix (j := i) last, ← selectedData_prefix (j := i) (some d)]
    rw [first_coeffs_eq_map_range, first_coeffs_eq_map_range, ← List.map_take,
      List.take_range, Nat.min_eq_left (Nat.succ_le_succ bound)]
    rfl
  · have invalid (l : Option ℕ) : ¬j < (selectedRows N k a l mode prefer).size := by
      rwa [selectedRows_size]
    simp [selectedPrefix, invalid, show (default : Column) = #[] from rfl]

theorem form_prefix_of_basis {b : BasisData} (h : basis N k a mode prefer = .ok b)
    (last : Option ℕ) (j : Fin b.coordinates.size) :
    first_coeffs (last.getD b.sturmBound + 1) (b.form (factorCharacters N a) j) =
      selectedPrefix N k a last mode prefer j := by
  have eq : selectedData N k a mode prefer = b := by rw [selectedData, h]; rfl
  subst b
  exact selectedData_prefix last j

/-- The 100 entries used by the coefficient attribute, beginning at the constant coefficient. -/
theorem selectedData_first100 (j : Fin (selectedData N k a mode prefer).coordinates.size) :
    first_coeffs 100 ((selectedData N k a mode prefer).form (factorCharacters N a) j) =
      selectedPrefix N k a (some 99) mode prefer j :=
  selectedData_prefix (some 99) j

theorem exists_selectedCuspForms [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsConrey a χ) (k : ℕ) (mode prefer : Bool) :
    let b := selectedData N k a mode prefer
    ∃ v : Fin b.coordinates.size → cuspFormsWithCharacter k χ, LinearIndependent ℂ v ∧
      ∀ j, ((v j).val : ℍ → ℂ) = b.form (factorCharacters N a) j := by
  cases run : basis N k a mode prefer with
  | error =>
    rw [selectedData, run]
    let empty : Fin 0 → cuspFormsWithCharacter k χ := Fin.elim0
    exact ⟨empty, (show LinearIndependent ℂ empty from linearIndependent_empty_type),
      fun j => Fin.elim0 j⟩
  | ok b =>
    rw [selectedData, run]
    obtain ⟨B, forms⟩ := basis_ok_of_isConrey hχ run
    exact ⟨B, B.linearIndependent, forms⟩

/-- The actual ordered family in the indicated cusp space, empty on error. -/
noncomputable def selectedCuspForms [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsConrey a χ) (k : ℕ) (allowTranslates preferCertifiable : Bool) :
    Fin (selectedData N k a allowTranslates preferCertifiable).coordinates.size →
      cuspFormsWithCharacter k χ :=
  (exists_selectedCuspForms hχ k allowTranslates preferCertifiable).choose

/-- Independence, the exact sparse expression and all Fourier windows hold even
before establishing spanning. There is no hypothesis on the output of either program. -/
theorem selectedCuspForms_spec [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : IsConrey a χ)
    (k : ℕ) (allowTranslates preferCertifiable : Bool) :
    let b := selectedData N k a allowTranslates preferCertifiable
    let v := selectedCuspForms hχ k allowTranslates preferCertifiable
    LinearIndependent ℂ v ∧ ∀ j, ((v j).val : ℍ → ℂ) = b.form (factorCharacters N a) j ∧
      ∀ last : Option ℕ, first_coeffs (last.getD b.sturmBound + 1) ((v j).val : ℍ → ℂ) =
        selectedPrefix N k a last allowTranslates preferCertifiable j := by
  obtain ⟨indep, forms⟩ :=
    (exists_selectedCuspForms hχ k allowTranslates preferCertifiable).choose_spec
  refine ⟨indep, fun j => ⟨forms j, fun last => ?_⟩⟩
  exact (congrArg (first_coeffs _) (forms j)).trans (selectedData_prefix last j)

/-- All four modes terminate in the dimension-zero branch before enumerating any products. -/
theorem basis_of_finrank_zero [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsConrey a χ) (ha : 0 < a) (hle : a ≤ N) (cop : a.Coprime N) (hk : 2 ≤ k)
    (zero : finrank ℂ (cuspFormsWithCharacter k χ) = 0) (mode prefer : Bool) :
    basis N k a mode prefer = .ok (selectedData N k a mode prefer) := by
  obtain ⟨cs, c, lookup, present⟩ := hχ
  have dim := (dimension_eq_finrank present hk).trans (congrArg Except.ok zero)
  have guard : (a == 0 || a > N || a.gcd N != 1) = false := by
    simp [ha.ne', Nat.not_lt.mpr hle, cop.gcd_eq_one]
  have success : (basis N k a mode prefer).isOk = true := by
    unfold basis searchBasis
    simp only [dite_eq_right (NeZero.ne N), ite_eq_right (Nat.not_lt.mpr hk), guard,
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
    split
    · rename_i e he
      simp [lookup] at he
    · rename_i cs' c' h
      cases h.symm.trans lookup
      rw [dim]
      rfl
  cases h : basis N k a mode prefer <;> simp_all [selectedData, Except.isOk, Except.toBool,
    Except.toOption]

/-- An empty-on-error wrapper gives a basis in every zero-dimensional character space. -/
theorem selectedData_isBasis_of_finrank_zero [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsConrey a χ) (zero : finrank ℂ (cuspFormsWithCharacter k χ) = 0) :
    (selectedData N k a mode prefer).IsBasis k χ (factorCharacters N a) := by
  cases h : basis N k a mode prefer with
  | ok b => simpa [selectedData, h, Except.toOption] using basis_ok_of_isConrey hχ h
  | error =>
    have size : (selectedData N k a mode prefer).coordinates.size = 0 := by
      rw [selectedData, h]; rfl
    exact ⟨(emptyCuspBasis zero).reindex (finCongr size.symm),
      fun j => Fin.elim0 (Fin.cast size j)⟩

/-- The length is the mathematical dimension. Every basis index denotes the sparse form
at that position and every inclusive Fourier window is the corresponding expansion row. -/
def CorrectSelection (N : ℕ) (k : ℤ) (a : ℕ) (χ : DirichletCharacter ℂ N)
    (allowTranslates preferCertifiable : Bool) : Prop :=
  let b := selectedData N k.toNat a allowTranslates preferCertifiable
  b.coordinates.size = finrank ℂ (cuspFormsWithCharacter k χ) ∧
    ∃ B : Basis (Fin b.coordinates.size) ℂ (cuspFormsWithCharacter k χ),
      ∀ j, ((B j).val : ℍ → ℂ) = b.form (factorCharacters N a) j ∧
        ∀ last : Option ℕ, first_coeffs (last.getD b.sturmBound + 1) ((B j).val : ℍ → ℂ) =
          selectedPrefix N k.toNat a last allowTranslates preferCertifiable j

theorem correctSelection_of_isBasis {N w a : ℕ} {χ : DirichletCharacter ℂ N}
    {mode prefer : Bool} (h : (selectedData N w a mode prefer).IsBasis w χ (factorCharacters N a)) :
    CorrectSelection N w a χ mode prefer := by
  obtain ⟨B, entry⟩ := h
  simp only [CorrectSelection, Int.toNat_natCast]
  refine ⟨?_, B, fun j => ⟨entry j, fun last => ?_⟩⟩
  · simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis B).symm
  · rw [entry j]
    exact selectedData_prefix last j

end WeightTwoCusps.Eisenstein.CuspBasis.Search
