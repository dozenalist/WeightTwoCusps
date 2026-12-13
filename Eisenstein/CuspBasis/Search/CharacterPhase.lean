module

public import Eisenstein.CuspBasis.Search.LabelSemantics
public import Eisenstein.FactorRealization

/-! The character-phase test of the selector is exact in the common cyclotomic embedding. -/

public noncomputable section

open DirichletCharacter

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The nebentypus of a catalogued factor, induced from its two primitive labels. -/
abbrev tableFactorCharacter {N : ℕ} (ts : Tables) (f : Factor) (level : f.beta.1 * f.alpha.1 ∣ N) :
    DirichletCharacter ℂ N :=
  raisedFactorCharacter (tableCharacter ts f.beta) (tableCharacter ts f.alpha) level

theorem tableFactorCharacter_apply {N m : ℕ} [NeZero N] [NeZero m] {ts : Tables} {f : Factor}
    (level : f.beta.1 * f.alpha.1 ∣ N)
    (ha : LabelLaws m f.alpha ts[f.alpha]!) (hb : LabelLaws m f.beta ts[f.beta]!)
    (u : (ZMod N)ˣ) :
    tableFactorCharacter ts f level u = ZMod.stdAddChar (1 : ZMod m) ^
      (commonExponent m ts[f.beta]! (u : ZMod N).val +
        commonExponent m ts[f.alpha]! (u : ZMod N).val) := by
  let _ : NeZero f.alpha.1 := ⟨ha.2.1.ne'⟩
  let _ : NeZero f.beta.1 := ⟨hb.2.1.ne'⟩
  have cop := ZMod.val_coe_unit_coprime u
  have db := (dvd_mul_right f.beta.1 f.alpha.1).trans level
  have da := (dvd_mul_left f.alpha.1 f.beta.1).trans level
  rw [tableFactorCharacter, raisedFactorCharacter, MulChar.mul_apply, changeLevel_eq_cast_of_dvd,
    changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val, ZMod.cast_eq_val, pow_add,
    hb.presents.eval_common hb.2.2.2.1 _ (cop.coprime_dvd_right db),
    ha.presents.eval_common ha.2.2.2.1 _ (cop.coprime_dvd_right da)]

/-- After weight, split prime and individual factor admissibility have been
checked, the remaining test succeeds exactly when the two induced characters
multiply to the requested nebentypus. This includes the unit of weight zero. -/
theorem productLaws_iff_character {N k m p : ℕ} [NeZero N] [NeZero m] {ts : Tables}
    {target : Character} {χ : DirichletCharacter ℂ N} (present : target.Presents χ)
    (order : target.order ∣ m) (c : ProductColumn)
    (labels : ∀ l ∈ c.labels, LabelLaws m l ts[l]!)
    (weight : c.factors.left.weight + c.factors.right.weight = k)
    (prime : c.prime = 1 ∨ c.prime = p)
    (left : FactorLaws N ts c.factors.left) (right : FactorLaws N ts c.factors.right) :
    ProductLaws N k m p ts target c ↔
      tableFactorCharacter ts c.factors.left (dvd_of_mul_left_dvd left.2.2.1) *
        tableFactorCharacter ts c.factors.right (dvd_of_mul_left_dvd right.2.2.1) = χ := by
  let A := tableFactorCharacter ts c.factors.left (dvd_of_mul_left_dvd left.2.2.1)
  let B := tableFactorCharacter ts c.factors.right (dvd_of_mul_left_dvd right.2.2.1)
  let e (u : ℕ) (l : Label) := commonExponent m ts[l]! u
  let sum (u : ℕ) := (e u c.factors.left.beta + e u c.factors.left.alpha) +
    (e u c.factors.right.beta + e u c.factors.right.alpha)
  let ζ := ZMod.stdAddChar (1 : ZMod m)
  have hA (u : (ZMod N)ˣ) : (A * B) u = ζ ^ sum (u : ZMod N).val := by
    rw [MulChar.mul_apply, tableFactorCharacter_apply _ (labels _ (by simp [ProductColumn.labels]))
      (labels _ (by simp [ProductColumn.labels])), tableFactorCharacter_apply _
      (labels _ (by simp [ProductColumn.labels])) (labels _ (by simp [ProductColumn.labels]))]
    exact (pow_add ..).symm
  have ht (u : (ZMod N)ˣ) : χ u = ζ ^ commonExponent m target (u : ZMod N).val := by
    simpa only [ZMod.natCast_zmod_val] using
      present.eval_common order _ (ZMod.val_coe_unit_coprime u)
  have prim := stdAddChar_primitive m
  have finite : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, NeZero.pos m, prim.pow_eq_one⟩
  have phase (x y : ℕ) : x ≡ y [MOD m] ↔ ζ ^ x = ζ ^ y := by
    rw [finite.pow_eq_pow_iff_modEq, ← prim.eq_orderOf]
  change _ ↔ A * B = χ
  constructor
  · intro h
    apply MulChar.ext
    intro u
    rw [hA, ht]
    exact (phase ..).mp (h.2.2.2.2 ⟨_, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime u))
  · intro h
    refine ⟨weight, prime, left, right, ?_⟩
    intro u cop
    let x := ZMod.unitOfCoprime u.val cop
    have hx : (x : ZMod N).val = u.val := ZMod.val_natCast_of_lt u.isLt
    have eq := (hA x).symm.trans
      ((congrArg (fun ψ : DirichletCharacter ℂ N => ψ (x : ZMod N)) h).trans (ht x))
    rw [hx] at eq
    exact (phase ..).mpr eq

end WeightTwoCusps.Eisenstein.CuspBasis.Search
