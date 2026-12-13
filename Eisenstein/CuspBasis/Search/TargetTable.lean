module

public import Eisenstein.CuspBasis.Search.Correctness
import all Eisenstein.CuspBasis.Search.Characters

/-! Certifying a Conrey label from its character table without evaluating basis selection. -/

@[expose] public section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- Read only the requested character. Other ambient tables stay in their thunk. -/
def targetTable (N a : ℕ) : Option (ℕ × List ℕ) :=
  (lookupTarget N a).toOption.map fun (_, c) =>
    (c.order, List.ofFn fun i : Fin N => c.exponent i.val)

/-- Checking the finite values in the ambient thunk certifies the entire lookup result. -/
theorem lookupTarget_of_forced {N a : ℕ} {cs : Array Character} {c : Character}
    (h : (lookupTarget N a).toOption.map (fun (s, t) => (s.get, t)) = some (cs, c)) :
    lookupTarget N a = .ok (Thunk.mk fun _ => cs, c) := by
  cases ht : lookupTarget N a with
  | error => simp [ht, Except.toOption] at h
  | ok pair =>
    obtain ⟨⟨t⟩, u⟩ := pair
    simp only [ht, Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

/-- A certificate for the finite exponent table identifies a generated or named character. -/
theorem isConrey_of_targetTable {N a r : ℕ} [NeZero N] [NeZero r]
    {xs : List ℕ} {hone hmul} (h : targetTable N a = some (r, xs)) :
    IsConrey a (CharacterKernel.characterOfExponents (exponentTableHom N r xs hone hmul)) := by
  cases ht : lookupTarget N a with
  | error => simp [targetTable, ht, Except.toOption] at h
  | ok pair =>
    obtain ⟨cs, c⟩ := pair
    simp only [targetTable, ht, Except.toOption, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have laws := lookupTarget_laws ht
    refine ⟨cs, c, ht, congrArg Prod.fst laws.1, laws.2.1.ne',
      fun u => laws.2.2.2.1 ⟨_, ZMod.val_lt _⟩, ?_⟩
    intro u
    rw [characterOfExponents_apply, ite_eq_left (ZMod.val_coe_unit_coprime u)]
    have read : (List.ofFn fun i : Fin N => c.exponent i.val).getD (u : ZMod N).val 0 =
        c.exponent (u : ZMod N).val := by
      simp [List.getD, ZMod.val_lt]
    rw [residueExponent, read]
    simpa only [Int.cast_natCast] using
      ZMod.stdAddChar_coe (N := c.order) (c.exponent (u : ZMod N).val : ℤ)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
