module

public import Eisenstein.CuspBasis.Search.Metadata
public import Eisenstein.CuspBasis.Search.CharacterSemantics
public import Eisenstein.CuspBasis.Search.Sieve
import Eisenstein.Tactic.ProductModularity
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.CharacterSemantics

/-! # Recovering the primitive complex characters of the selected product labels -/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem exponent_mod {N : ℕ} {c : Character} (hl : c.label.1 = N) (n : ℕ) :
    c.exponent (n % N) = c.exponent n := by simp [Character.exponent, hl]

theorem Character.Presents.unique {N : ℕ} [NeZero N] {c : Character}
    {χ ψ : DirichletCharacter ℂ N} (h : c.Presents χ) (g : c.Presents ψ) : χ = ψ := by
  apply MulChar.ext
  intro u
  exact (h.value u).trans (g.value u).symm

theorem TargetLaws.exists_character {l : Label} [NeZero l.1] {c : Character}
    (laws : TargetLaws l.1 l.2 c) : ∃ χ : DirichletCharacter ℂ l.1, c.Presents χ := by
  obtain ⟨hl, ho, hone, reduced, mul⟩ := laws
  let _ : NeZero c.order := ⟨ho.ne'⟩
  have level := congrArg Prod.fst hl
  let ρ : (ZMod l.1)ˣ →* Multiplicative (ZMod c.order) := {
    toFun := fun u ↦ Multiplicative.ofAdd (c.exponent (u : ZMod l.1).val : ZMod c.order)
    map_one' := by
      apply congrArg Multiplicative.ofAdd
      simp only [Units.val_one, ZMod.val_one_eq_one_mod, exponent_mod level, hone, Nat.cast_zero]
    map_mul' := by
      intro a b
      apply congrArg Multiplicative.ofAdd
      change (c.exponent ((a : ZMod l.1) * (b : ZMod l.1)).val : ZMod c.order) =
        (c.exponent (a : ZMod l.1).val : ZMod c.order) +
          (c.exponent (b : ZMod l.1).val : ZMod c.order)
      rw [ZMod.val_mul, exponent_mod level, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']
      exact mul ⟨_, ZMod.val_lt _⟩ ⟨_, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime a)
        (ZMod.val_coe_unit_coprime b) }
  refine ⟨CharacterKernel.characterOfExponents ρ, level, ho.ne',
    fun u ↦ reduced ⟨_, ZMod.val_lt _⟩, ?_⟩
  intro u
  have he := ZMod.stdAddChar_coe (N := c.order) (c.exponent (u : ZMod l.1).val : ℤ)
  rw [CharacterKernel.characterOfExponents, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
  change ZMod.stdAddChar (c.exponent (u : ZMod l.1).val : ZMod c.order) = _
  simpa only [Int.cast_natCast] using he

theorem LabelLaws.exists_character {m : ℕ} {l : Label} [NeZero l.1] {c : Character}
    (h : LabelLaws m l c) : ∃ χ : DirichletCharacter ℂ l.1, c.Presents χ :=
  TargetLaws.exists_character (l := l) ⟨h.1, h.2.2.1, h.2.2.2.2.2.1⟩

open Classical in
/-- The unique character presented by the table on every used label. -/
def tableCharacter (tables : Tables) (l : Label) : DirichletCharacter ℂ l.1 :=
  if h : l.1 = 0 then 1 else
    letI : NeZero l.1 := ⟨h⟩
    if e : ∃ χ : DirichletCharacter ℂ l.1, tables[l]!.Presents χ then e.choose else 1

theorem LabelLaws.presents {m : ℕ} {l : Label} [NeZero l.1] {tables : Tables}
    (h : LabelLaws m l tables[l]!) : tables[l]!.Presents (tableCharacter tables l) := by
  rw [tableCharacter, dite_eq_right (NeZero.ne l.1), dite_eq_left h.exists_character]
  exact h.exists_character.choose_spec

theorem LabelLaws.primitive {m : ℕ} {l : Label} [NeZero l.1] {tables : Tables}
    (h : LabelLaws m l tables[l]!) : (tableCharacter tables l).IsPrimitive := by
  apply primitive_of_kernel h.presents.kernel
  intro d hd
  obtain ⟨i, hc, hi, he⟩ := h.2.2.2.2.2.2 d hd
  have hv : (((ZMod.unitOfCoprime i.val hc : (ZMod l.1)ˣ) : ZMod l.1)).val = i.val :=
    ZMod.val_natCast_of_lt i.isLt
  simp only [CharacterDimension.trivialOnReductionKernel, decide_eq_false_iff_not]
  intro all
  have e := all (ZMod.unitOfCoprime i.val hc) (hv.symm ▸ hi)
  change (tables[l]!.exponent _ == 0) = true at e
  exact he (hv ▸ (beq_iff_eq.mp e))

theorem Character.Presents.eval_common {N m : ℕ} [NeZero N] [NeZero m] {c : Character}
    {χ : DirichletCharacter ℂ N} (hc : c.Presents χ) (hd : c.order ∣ m) (n : ℕ)
    (hn : n.Coprime N) : χ (n : ZMod N) = ZMod.stdAddChar (1 : ZMod m) ^ commonExponent m c n := by
  let _ : NeZero c.order := ⟨hc.order_ne_zero⟩
  have e := hc.onUnits (ZMod.unitOfCoprime n hn)
  change χ (n : ZMod N) = ZMod.stdAddChar (c.exponent (n : ZMod N).val : ZMod c.order) at e
  rw [ZMod.val_natCast, exponent_mod hc.level, stdAddChar_natCast] at e
  rw [commonExponent, pow_mul, root_stride m c.order (m / c.order) (Nat.mul_div_cancel' hd).symm, e]

theorem Character.Presents.minusOne {N : ℕ} [NeZero N] {c : Character}
    {χ : DirichletCharacter ℂ N} (hc : c.Presents χ) :
    χ (-1) = (-1 : ℂ) ^ (if c.exponent (N - 1) = 0 then 0 else 1 : ℕ) := by
  have hv : (-1 : ZMod N).val = N - 1 := by
    cases N with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ n => exact ZMod.val_neg_one n
  by_cases e : c.exponent (N - 1) = 0
  · simpa only [e, ite_true, pow_zero] using character_neg_one_even hc.kernel (by
      change (c.exponent (-1 : ZMod N).val == 0) = true; simp [hv, e])
  · simpa only [e, ite_false, pow_one] using character_neg_one_odd hc.kernel (by
      change (c.exponent (-1 : ZMod N).val == 0) = false; simp [hv, e])

def labelData (m : ℕ) (tables : Tables) (l : Label) : CharData :=
  {charData m tables[l]! with level := l.1}

theorem LabelLaws.data_eq {m tables l} (h : LabelLaws m l tables[l]!) :
    charData m tables[l]! = labelData m tables l := by
  simp [charData, labelData, h.1]

theorem LabelLaws.value {m : ℕ} [NeZero m] {l : Label} [NeZero l.1] {tables : Tables}
    (h : LabelLaws m l tables[l]!) (n : ℕ) :
    tableCharacter tables l (n : ZMod l.1) =
      cyclotomicValue m ((labelData m tables l).value n) := by
  rw [← h.data_eq, charData_value, h.1]
  by_cases hn : n.Coprime l.1
  · rw [ite_eq_left hn]
    exact h.presents.eval_common h.2.2.2.1 n hn
  · rw [ite_eq_right hn]
    exact MulChar.map_nonunit _ fun hu ↦ hn ((ZMod.isUnit_iff_coprime ..).mp hu)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
