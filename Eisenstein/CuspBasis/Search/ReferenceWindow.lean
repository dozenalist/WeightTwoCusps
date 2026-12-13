module

public import Eisenstein.CuspBasis.Search.Selected
import all Eisenstein.CuspBasis.Search.Correctness

/-! Read an exact selected window with a verified table of primitive characters. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Once the ordered sparse record and its character table have been checked, a
literal window only needs Fourier arithmetic at the requested inclusive degree. -/
theorem selectedPrefix_eq_reference {N k a : ℕ} {mode prefer : Bool} {b : BasisData}
    [NeZero b.fieldOrder] {cs c tables ind}
    (run : basis N k a mode prefer = .ok b) (lookup : lookupTarget N a = .ok (cs, c))
    (primitive : primitiveCharacters N cs.get = .ok (tables, ind))
    (degree : ℕ) (j : Fin b.coordinates.size) :
    selectedPrefix N k a (some degree) mode prefer j =
      ((referenceRows (.ofOrder b.fieldOrder tables) b.products b.coordinates
        degree)[j.val]!.extract 0 (degree + 1)).toList.map (cyclotomicValue b.fieldOrder) := by
  obtain ⟨hn, hk, hl, hw, _⟩ := basis_ok_parameters run
  let _ : NeZero N := ⟨hn⟩
  obtain ⟨cs', c', lookup', cert⟩ := basis_ok_prefixes run
  cases lookup'.symm.trans lookup
  rcases cert with empty | ⟨_, _, p, prim, _, hp, hs, laws, _⟩
  · exact Fin.elim0 (Fin.cast empty j)
  rw [hl] at prim hs laws
  rw [hw] at laws
  cases prim.symm.trans primitive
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
  rw [← form_prefix_of_basis run (some degree) j, chars]
  exact model.firstCoeffs j (le_refl _)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
