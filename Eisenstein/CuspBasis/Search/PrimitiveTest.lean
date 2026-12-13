module

public import Eisenstein.CuspBasis.Search.ToricCatalogue
import all Eisenstein.CuspBasis.Search.CharacterSemantics
import all Eisenstein.CuspBasis.Search.Candidates
import all Eisenstein.CuspBasis.Search.ToricCatalogue
import Eisenstein.Tactic.ProductModularity
import all Dimension.Character.Arithmetic

/-! Relating the executable proper-divisor filter to primitivity of a complex character. -/

public noncomputable section
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- On any table presenting a character, the finite filter used by
`primitiveCatalogue` is precisely equality of the conductor with the level. -/
theorem Character.Presents.primitiveKernel_iff {N a : ℕ} [NeZero N] {c : Character}
    {χ : DirichletCharacter ℂ N} (h : c.Presents χ) :
    PrimitiveKernel (N, a) c ↔ χ.IsPrimitive := by
  constructor
  · intro passes
    apply primitive_of_kernel h.kernel
    intro d hd
    obtain ⟨i, cop, modEq, nonzero⟩ := passes d hd
    have hv : (((ZMod.unitOfCoprime i.val cop : (ZMod N)ˣ) : ZMod N)).val = i.val :=
      ZMod.val_natCast_of_lt i.isLt
    simp only [CharacterDimension.trivialOnReductionKernel, decide_eq_false_iff_not]
    intro all
    have e := all (ZMod.unitOfCoprime i.val cop) (hv.symm ▸ modEq)
    exact nonzero (hv ▸ beq_iff_eq.mp e)
  · intro prim d hd
    obtain ⟨divides, lt⟩ := Nat.mem_properDivisors.mp hd
    have test : CharacterDimension.trivialOnReductionKernel h.kernel.contains d ≠ true := by
      intro hit
      have dvd := (CharacterDimension.trivialOnReductionKernel_iff h.kernel divides).mp hit
      rw [(DirichletCharacter.isPrimitive_def _).mp prim] at dvd
      exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_dvd_of_pos divides (NeZero.pos N)) lt) dvd
    have absent : ¬∀ u : (ZMod N)ˣ, (u : ZMod N).val % d = 1 % d →
        h.kernel.contains u = true := fun all => test (decide_eq_true all)
    obtain ⟨u, bad⟩ := Classical.not_forall.mp absent
    by_cases e : (u : ZMod N).val % d = 1 % d
    · refine ⟨⟨_, ZMod.val_lt _⟩, ZMod.val_coe_unit_coprime u, e, ?_⟩
      intro zero
      exact bad fun _ => beq_iff_eq.mpr zero
    · exact (bad fun he => (e he).elim).elim

/-- It suffices to find the primitive characters in the actual induced-label array
with valid exponent tables. The conductor filter and identity of the resulting
characters follow from the presentation. -/
theorem coversPrimitiveLabels_of_presentations {N m : ℕ} {cat : PrimitiveCatalogue}
    (find : ∀ (f : ℕ+) (φ : DirichletCharacter ℂ (f : ℕ)), (f : ℕ) ∣ N → φ.IsPrimitive →
      ∃ a, (f.val, a) ∈ cat.labels ∧ TableEntry (f.val, a) cat.tables[(f.val, a)]! ∧
        cat.tables[(f.val, a)]!.order ∣ m ∧ cat.tables[(f.val, a)]!.Presents φ) :
    CoversPrimitiveLabels N m cat := by
  intro f φ fd prim
  obtain ⟨a, mem, entry, order, presents⟩ := find f φ fd prim
  have laws := label_ok entry (presents.primitiveKernel_iff.mpr prim) order
  exact ⟨a, mem, laws, laws.presents.unique presents⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
