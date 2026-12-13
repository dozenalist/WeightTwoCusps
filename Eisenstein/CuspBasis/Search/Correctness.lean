module

public import Eisenstein.CuspBasis.Search.ProductSemantics
import all Eisenstein.CuspBasis.Search
import Dimension.Gamma_0.Index

/-! # A successful native product basis is a complex basis of the cusp space -/

@[expose] public noncomputable section

open CongruenceSubgroup

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

open Classical in
/-- The complex character at the input label, in the positive-root convention used by the
executable. A successful lookup has a unique such character. -/
def targetCharacter (N a : ℕ) : DirichletCharacter ℂ N :=
  if hn : N = 0 then 1 else
  letI : NeZero N := ⟨hn⟩
  match lookupTarget N a with
  | .ok (_, c) => if e : ∃ χ : DirichletCharacter ℂ N, c.Presents χ then e.choose else 1
  | .error _ => 1

/-- Interpret the factor labels using precisely the primitive-character catalogue of this run. -/
def factorCharacters (N a : ℕ) (l : Label) : DirichletCharacter ℂ l.1 :=
  tableCharacter (((lookupTarget N a).bind fun cs ↦
    Prod.fst <$> primitiveCharacters N cs.1.get).toOption.getD {}) l

theorem isConrey_targetCharacter {N a : ℕ} [NeZero N] {cs c}
    (ht : lookupTarget N a = .ok (cs, c)) : IsConrey a (targetCharacter N a) := by
  have ex := TargetLaws.exists_character (l := (N,a)) (lookupTarget_laws ht)
  exact ⟨cs, c, ht, by
    simpa [targetCharacter, NeZero.ne N, ht, dite_eq_left ex] using ex.choose_spec⟩

/-- Use a supplied mathematical character identified with the input label. The only
computational hypothesis is successful execution of `basis`. -/
theorem basis_ok_of_isConrey {N k a : ℕ} [NeZero N] {mode prefer : Bool} {b : BasisData}
    {χ : DirichletCharacter ℂ N} (hχ : IsConrey a χ) (run : basis N k a mode prefer = .ok b) :
    b.IsBasis k χ (factorCharacters N a) := by
  obtain ⟨_, hk, hl, hw, _, hbound, _⟩ := basis_ok_parameters run
  obtain ⟨cs, c, lookup, hprefix⟩ := basis_ok_prefixes run
  obtain ⟨cs', c', lookup', present⟩ := hχ
  cases lookup'.symm.trans lookup
  rcases hprefix with empty | ⟨tables, ind, p, primitive, hm, hp, hs, laws, cert⟩
  · exact basis_ok_empty ⟨_, _, lookup, present⟩ run empty _
  · let _ : NeZero b.fieldOrder := ⟨hm⟩
    rw [hl] at primitive hs laws
    rw [hw] at laws
    let q : ℕ+ := ⟨p, hp.pos⟩
    have split : ((q : ℕ) : ZMod N) = 1 := by
      change (p : ZMod N) = 1
      simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 N).2 hs
    have bound : b.sturmBound = k * (Gamma0 N).index / 12 := by
      rw [hbound]
      change k * ⌊CongruenceIndex.psi N⌋₊ / 12 = _
      rw [← CongruenceIndex.Gamma0_index', Nat.floor_natCast]
    have chars : factorCharacters N a = tableCharacter tables := by
      funext l
      simp [factorCharacters, lookup, primitive, Except.bind]
      rfl
    rw [chars]
    exact basis_of_certificate (by omega) hw bound (basis_ok_finrank ⟨_, _, lookup, present⟩ run)
      (p := q) hp split (modelsOfMetadata (p := q) present (by omega) hw hp split laws) cert

/-- In either search mode, every successful return is a basis of the indicated cusp space.
The vectors are exactly the sparse expressions in the returned order, using one-based product
indices and the returned cyclotomic power basis. -/
theorem basis_ok_of_run {N k a : ℕ} {mode prefer : Bool} {b : BasisData}
    (run : basis N k a mode prefer = .ok b) :
    b.IsBasis k (targetCharacter N a) (factorCharacters N a) := by
  let _ : NeZero N := ⟨(basis_ok_parameters run).1⟩
  obtain ⟨_, _, lookup, _⟩ := basis_ok_prefixes run
  exact basis_ok_of_isConrey (isConrey_targetCharacter lookup) run

/-- Each returned row is the actual Fourier prefix of the corresponding basis vector.
The last degree is inclusive, also for windows shorter or longer than the Sturm bound. -/
theorem basisWithExpansion_ok_of_run {N k a : ℕ} {mode prefer : Bool} {last : Option ℕ}
    {b : BasisData} {rows : Array Column}
    (run : basisWithExpansion N k a last mode prefer = .ok (b, rows)) :
    rows.size = b.coordinates.size ∧ ∀ j : Fin b.coordinates.size,
      ∃ hm : NeZero b.fieldOrder, first_coeffs (last.getD b.sturmBound + 1)
        (b.form (factorCharacters N a) j) =
        rows[j.val]!.toList.map (@cyclotomicValue b.fieldOrder hm) := by
  have hb := basisWithExpansion_basis run
  obtain ⟨hn, hk, hl, hw, _, _, _⟩ := basis_ok_parameters hb
  let _ : NeZero N := ⟨hn⟩
  obtain ⟨cs, c, lookup, spec⟩ := basisWithExpansion_spec run
  rcases spec with ⟨empty, rfl⟩ | ⟨tables, ind, prec, primitive, le, rfl⟩
  · exact ⟨empty.symm, fun j ↦ Fin.elim0 (Fin.cast empty j)⟩
  refine ⟨by simp [referenceRows], fun j ↦ ?_⟩
  obtain ⟨cs', c', lookup', cert⟩ := basis_ok_prefixes hb
  cases lookup'.symm.trans lookup
  rcases cert with empty | ⟨_, _, p, primitive', hm, hp, hs, laws, _⟩
  · exact Fin.elim0 (Fin.cast empty j)
  cases primitive'.symm.trans primitive
  let _ : NeZero b.fieldOrder := ⟨hm⟩
  rw [hl] at primitive hs laws
  rw [hw] at laws
  obtain ⟨_, _, eq, present⟩ := isConrey_targetCharacter lookup
  cases eq.symm.trans lookup
  let q : ℕ+ := ⟨p, hp.pos⟩
  have split : ((q : ℕ) : ZMod N) = 1 := by
    change (p : ZMod N) = 1
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff p 1 N).2 hs
  let model := modelsOfMetadata (b := b) (p := q) present (by omega) hw hp split laws
  have chars : factorCharacters N a = tableCharacter tables := by
    funext l
    simp [factorCharacters, lookup, primitive, Except.bind]
    rfl
  refine ⟨inferInstance, ?_⟩
  rw [chars]
  have hj : j.val < (referenceRows (.ofOrder b.fieldOrder tables) b.products
      b.coordinates prec).size := by simp [referenceRows]
  simpa only [getElem!_pos, Array.size_map, hj, Array.getElem_map] using
    model.firstCoeffs j (Nat.succ_le_succ le)

/-- Specification of the executable at its actual result, with no evaluation premise.
An expansion preserves the basis search's exact error. On success its rows give the
analytic coefficients of precisely that search's forms, at any requested precision. -/
theorem basisWithExpansion_ok (N k a : ℕ) (last : Option ℕ) (mode prefer : Bool) :
    match basisWithExpansion N k a last mode prefer with
    | .error msg => basis N k a mode prefer = .error msg
    | .ok (b, rows) =>
      basis N k a mode prefer = .ok b ∧ rows.size = b.coordinates.size ∧
        ∀ j : Fin b.coordinates.size, ∃ hm : NeZero b.fieldOrder,
          first_coeffs (last.getD b.sturmBound + 1) (b.form (factorCharacters N a) j) =
            rows[j.val]!.toList.map (@cyclotomicValue b.fieldOrder hm) := by
  cases run : basisWithExpansion N k a last mode prefer with
  | error msg =>
    unfold basisWithExpansion at run
    cases h : searchBasis N k a mode prefer with
    | error => simpa [basis, h, Functor.map, Except.map, bind, Except.bind] using run
    | ok pair => obtain ⟨b, expand⟩ := pair; simp [h, bind, Except.bind, pure, Except.pure] at run
  | ok pair =>
    obtain ⟨b, rows⟩ := pair
    exact ⟨basisWithExpansion_basis run, basisWithExpansion_ok_of_run run⟩

/-- Every term of a returned vector refers to an existing one-based product identifier. -/
theorem basis_ok_product_indices {N k a : ℕ} {mode prefer : Bool} {b : BasisData}
    (run : basis N k a mode prefer = .ok b) (j : Fin b.coordinates.size) :
    ∀ t ∈ b.coordinates[j], 0 < t.1 ∧ t.1 ≤ b.products.size := by
  obtain ⟨_, _, _, h⟩ := basis_ok_prefixes run
  rcases h with e | ⟨_, _, _, _, _, _, _, _, cert⟩
  · exact Fin.elim0 (Fin.cast e j)
  · exact cert.indices j

/-- Run the same native computation and return its data with the basis theorem attached.
The proof field is erased during compilation. -/
def certifiedBasis (N k : ℕ) (a := 1) (allowTranslates := true) (preferCertifiable := false) :
    Except String {b : BasisData // b.IsBasis k (targetCharacter N a) (factorCharacters N a)} :=
  match h : basis N k a allowTranslates preferCertifiable with
  | .error message => .error message
  | .ok b => .ok ⟨b, basis_ok_of_run h⟩

@[simp] theorem certifiedBasis_data (N k a : ℕ) (mode : Bool) (prefer := false) :
    Subtype.val <$> certifiedBasis N k a mode prefer = basis N k a mode prefer := by
  unfold certifiedBasis
  split <;> symm <;> assumption

/-- Package the original ordered product expressions as a Mathlib basis. -/
def basisOfOk {N k a : ℕ} {mode prefer : Bool} {b : BasisData}
    (run : basis N k a mode prefer = .ok b) :
    Module.Basis (Fin b.coordinates.size) ℂ (cuspFormsWithCharacter k (targetCharacter N a)) :=
  (basis_ok_of_run run).choose

@[simp] theorem basisOfOk_apply {N k a : ℕ} {mode prefer : Bool} {b : BasisData}
    (run : basis N k a mode prefer = .ok b) (j : Fin b.coordinates.size) :
    ((basisOfOk run j).val : UpperHalfPlane → ℂ) = b.form (factorCharacters N a) j :=
  (basis_ok_of_run run).choose_spec j

end WeightTwoCusps.Eisenstein.CuspBasis.Search
