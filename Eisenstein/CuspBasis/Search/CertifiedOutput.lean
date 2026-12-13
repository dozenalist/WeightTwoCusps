module

public import Eisenstein.CuspBasis.Search.Correctness
public import Eisenstein.CuspBasis.RationalPrefix
public import Eisenstein.CuspBasis.Entries

/-! Certified analytic interpretation of a successful search and its Fourier rows. -/

@[expose] public noncomputable section
open Module UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Keep rational entries as rational casts when exposing the computed prefix. -/
def coefficientValue (m : ℕ) : Poly → ℂ
  | [] => 0
  | [q] => (q : ℂ)
  | p => if h : m = 0 then 0 else
      letI : NeZero m := ⟨h⟩
      cyclotomicValue m p

theorem coefficientValue_eq (m : ℕ) [NeZero m] (p : Poly) :
    coefficientValue m p = cyclotomicValue m p := by
  cases p with
  | nil => rfl
  | cons q t => cases t with
    | nil => exact (Tactic.cyclotomicValue_singleton m q).symm
    | cons => simp [coefficientValue, NeZero.ne m]

/-- The producer's data contract. It covers the entire ordered basis and every entry
of its Fourier window, in the character field used by this invocation. -/
def ExpansionCorrect (N k a : ℕ) (last : Option ℕ) (out : BasisData × Array Column) : Prop :=
  let (b, rows) := out
  b.IsBasis k (targetCharacter N a) (factorCharacters N a) ∧
    rows.size = b.coordinates.size ∧ ∀ j : Fin b.coordinates.size,
      first_coeffs (last.getD b.sturmBound + 1) (b.form (factorCharacters N a) j) =
        rows[j.val]!.toList.map (coefficientValue b.fieldOrder)

/-- Execute the search once, attaching the basis and coefficient proofs to its data.
The compiler erases the proof field. The original search error is propagated intact. -/
def certifiedBasisWithExpansion (N k a : ℕ) (last : Option ℕ) (mode prefer : Bool) :
    Except String {out // ExpansionCorrect N k a last out} :=
  match h : basisWithExpansion N k a last mode prefer with
  | .error msg => .error msg
  | .ok (b, rows) => .ok ⟨(b, rows), by
      have spec := basisWithExpansion_ok N k a last mode prefer
      rw [h] at spec
      refine ⟨basis_ok_of_run spec.1, spec.2.1, fun j => ?_⟩
      obtain ⟨hm, eq⟩ := spec.2.2 j
      let := hm
      simpa only [funext (coefficientValue_eq b.fieldOrder)] using eq⟩

@[simp] theorem certifiedBasisWithExpansion_data (N k a : ℕ) (last : Option ℕ)
    (mode prefer : Bool) :
    Subtype.val <$> certifiedBasisWithExpansion N k a last mode prefer =
      basisWithExpansion N k a last mode prefer := by
  unfold certifiedBasisWithExpansion
  split <;> symm <;> assumption

/-- Both analytic conclusions follow from the same successful invocation. -/
theorem certifiedOutput {N k a last : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {b : BasisData} {rows : Array Column} {mode prefer : Bool}
    (run : basisWithExpansion N k a (some last) mode prefer = .ok (b, rows))
    (hχ : IsConrey a χ) :
    ∃ B : Basis (Fin b.coordinates.size) ℂ (cuspFormsWithCharacter k χ),
      ∀ j, ((B j).val : ℍ → ℂ) = b.form (factorCharacters N a) j ∧
        first_coeffs (last + 1) (b.form (factorCharacters N a) j) =
          rows[j.val]!.toList.map (coefficientValue b.fieldOrder) := by
  obtain ⟨B, hB⟩ := basis_ok_of_isConrey hχ (basisWithExpansion_basis run)
  have hr := (basisWithExpansion_ok_of_run run).2
  refine ⟨B, fun j ↦ ⟨hB j, ?_⟩⟩
  obtain ⟨hm, h⟩ := hr j
  let := hm
  rw [show coefficientValue b.fieldOrder = cyclotomicValue b.fieldOrder from
    funext (coefficientValue_eq _)]
  exact h

/-- Store both proofs on the basis so the coefficient attribute can project the row. -/
def basisWithCertifiedEntries {N k a last d : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {b : BasisData} {rows : Array Column} {mode prefer : Bool}
    (run : basisWithExpansion N k a (some last) mode prefer = .ok (b, rows))
    (hχ : IsConrey a χ) (size : b.coordinates.size = d) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter k χ) :=
  let cert := certifiedOutput run hχ
  let index := finCongr size
  basisWithEntries (fun j ↦ withVerifiedPrefix (b.form (factorCharacters N a) (index.symm j))
    _ (cert.choose_spec (index.symm j)).2)
    (cert.choose.reindex index) (fun j ↦ by
      rw [Basis.reindex_apply]
      exact (cert.choose_spec (index.symm j)).1)

theorem basisWithCertifiedEntries_prefix {N k a last d : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} {b : BasisData} {rows : Array Column} {mode prefer : Bool}
    (run : basisWithExpansion N k a (some last) mode prefer = .ok (b, rows))
    (hχ : IsConrey a χ) (size : b.coordinates.size = d) (j : Fin d) :
    first_coeffs (last + 1) ((basisWithCertifiedEntries run hχ size j).val : ℍ → ℂ) =
      rows[j.val]!.toList.map (coefficientValue b.fieldOrder) := by
  unfold basisWithCertifiedEntries
  rw [basisWithEntries_apply]
  exact ((certifiedOutput run hχ).choose_spec _).2

end WeightTwoCusps.Eisenstein.CuspBasis.Search
