module

public import Eisenstein.CuspBasis.Search.Fourier
import all Eisenstein.CuspBasis.Search.Characters

/-! # Finite checks on the selected primitive character labels and products -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

@[expose] def ProductColumn.labels (c : ProductColumn) : List Label :=
  [c.factors.left.alpha, c.factors.left.beta, c.factors.right.alpha, c.factors.right.beta]

private theorem zero_exponent (c : Character) (hz : c.exponents.all (· == 0)) (n : ℕ) :
    c.exponent n = 0 := by
  simp only [Character.exponent, getElem!_def]
  cases e : c.exponents[n % c.label.1]? with
  | none => rfl
  | some x =>
    exact beq_iff_eq.mp (Array.all_eq_true_iff_forall_mem.mp hz x (Array.mem_of_getElem? e))

private def residueValue {N : ℕ} (c : Character) (x : ZMod N) : ZMod c.order := c.exponent x.val

private def MultLaw {N : ℕ} (c : Character) (x : ZMod N) : Prop :=
  ∀ y : ZMod N, y.val.Coprime N → residueValue c (x*y) = residueValue c x + residueValue c y

private def GoodResidue {N : ℕ} (c : Character) (x : ZMod N) := IsUnit x ∧ MultLaw c x

private theorem good_mul {N : ℕ} [NeZero N] {c : Character} {x y : ZMod N}
    (hx : GoodResidue c x) (hy : GoodResidue c y) : GoodResidue c (x*y) := by
  have cop (v : ZMod N) : IsUnit v ↔ v.val.Coprime N := by
    simpa only [ZMod.natCast_zmod_val] using ZMod.isUnit_iff_coprime v.val N
  refine ⟨hx.1.mul hy.1, ?_⟩
  intro z hz
  rw [mul_assoc, hx.2 _ ((cop _).mp (hy.1.mul ((cop _).mpr hz))), hy.2 _ hz,
    hx.2 _ ((cop _).mp hy.1), add_assoc]

private abbrev Residues (N : ℕ) (c : Character) :=
  Std.DHashMap Nat (fun i ↦ PLift (GoodResidue c (i : ZMod N)))

/-- Test multiplication by each new generator on all units. The products of the generators
inherit the law. The final coverage test accounts for every unit modulo the level. -/
def checkExponentMultiplication (N : ℕ) [NeZero N] (c : Character) (hl : c.label.1 = N)
    (ho : 0 < c.order) (hone : c.exponent 1 = 0) :
    Option (PLift (∀ i j : Fin N, i.val.Coprime N → j.val.Coprime N →
      c.exponent (i.val*j.val) % c.order = (c.exponent i.val + c.exponent j.val) % c.order)) :=
    Id.run do
  let _ : NeZero c.order := ⟨ho.ne'⟩
  have emod (i : Nat) : c.exponent (i % N) = c.exponent i := by simp [Character.exponent, hl]
  have unitLaw : GoodResidue c (1 : ZMod N) := by
    refine ⟨isUnit_one, fun y _ ↦ ?_⟩
    simp [residueValue, ZMod.val_one_eq_one_mod, emod, hone]
  let mut seen : Residues N c := ({} : Residues N c).insert (1 : ZMod N).val
    ⟨by rw [ZMod.natCast_zmod_val]; exact unitLaw⟩
  for g in [:N] do
    if seen.contains g then continue
    if hg : g.Coprime N then
      let gen := (g : ZMod N)
      let _ : Decidable (MultLaw c gen) := by unfold MultLaw; infer_instance
      if hgLaw : MultLaw c gen then
        have valid : GoodResidue c gen := ⟨(ZMod.isUnit_iff_coprime g N).mpr hg, hgLaw⟩
        let subgroup := seen
        let mut power : {x : ZMod N // GoodResidue c x} := ⟨gen, valid⟩
        for _ in [:N] do
          if subgroup.contains power.val.val then break
          for ⟨a, h⟩ in subgroup do
            let x := power.val * (a : ZMod N)
            seen := seen.insert x.val ⟨by
              rw [ZMod.natCast_zmod_val]; exact good_mul power.property h.down⟩
          power := ⟨power.val * gen, good_mul power.property valid⟩
      else return none
  if covers : ∀ i : Fin N, i.val.Coprime N → seen.contains i.val = true then
    return some ⟨by
      intro i j hi hj
      have g := (seen.get i.val ((Std.DHashMap.contains_iff_mem).mp (covers i hi))).down
      have e := g.2 (j.val : ZMod N) (by simpa only [ZMod.val_natCast_of_lt j.isLt] using hj)
      simpa only [residueValue, ZMod.val_mul, ZMod.val_natCast_of_lt i.isLt,
        ZMod.val_natCast_of_lt j.isLt, emod, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] using e⟩
  return none

instance (N c) : Decidable (ExponentLaws N c) :=
  if h : c.order = 1 ∧ c.exponents.all (· == 0) then
    .isTrue (by simp [ExponentLaws, zero_exponent c h.2, h.1])
  else if h : 16 ≤ N ∧ c.label.1 = N ∧ 0 < c.order ∧ c.exponent 1 = 0 then
    letI : NeZero N := ⟨by omega⟩
    if hr : ∀ i : Fin N, c.exponent i.val < c.order then
      match checkExponentMultiplication N c h.2.1 h.2.2.1 h.2.2.2 with
      | some hm => .isTrue ⟨h.2.2.2, hr, hm.down⟩
      | none => by unfold ExponentLaws; infer_instance
    else .isFalse fun hl ↦ hr hl.2.1
  else by unfold ExponentLaws; infer_instance

instance (N a c) : Decidable (TargetLaws N a c) := by unfold TargetLaws; infer_instance

@[expose] def LabelLaws (m : ℕ) (l : Label) (c : Character) : Prop :=
  c.label = l ∧ 0 < l.1 ∧ 0 < c.order ∧ c.order ∣ m ∧ (l.1 = 1 → l.2 = 1) ∧
  ExponentLaws l.1 c ∧
  ∀ d ∈ l.1.properDivisors, ∃ i : Fin l.1, i.val.Coprime l.1 ∧
    i.val % d = 1 % d ∧ c.exponent i.val ≠ 0

instance (m l c) : Decidable (LabelLaws m l c) := by unfold LabelLaws; infer_instance

@[expose] def commonExponent (m : ℕ) (c : Character) (n : ℕ) := m / c.order * c.exponent n

@[expose] def FactorLaws (N : ℕ) (tables : Tables) (f : Factor) : Prop :=
  (0 < f.weight ∨ f = Factor.unit) ∧ 0 < f.dilation ∧ f.dilation * (f.beta.1 * f.alpha.1) ∣ N ∧
    (if tables[f.beta]!.exponent (f.beta.1 - 1) = 0 then 0 else 1) +
    (if tables[f.alpha]!.exponent (f.alpha.1 - 1) = 0 then 0 else 1) ≡ f.weight [MOD 2]

instance (N tables f) : Decidable (FactorLaws N tables f) := by unfold FactorLaws; infer_instance

@[expose] def ProductLaws (N k m p : ℕ) (tables : Tables) (target : Character)
    (c : ProductColumn) : Prop :=
  c.factors.left.weight + c.factors.right.weight = k ∧ (c.prime = 1 ∨ c.prime = p) ∧
  FactorLaws N tables c.factors.left ∧ FactorLaws N tables c.factors.right ∧
  ∀ u : Fin N, u.val.Coprime N →
    let e (l : Label) := commonExponent m tables[l]! u.val
    e c.factors.left.beta + e c.factors.left.alpha +
      (e c.factors.right.beta + e c.factors.right.alpha) ≡ commonExponent m target u.val [MOD m]

instance (N k m p t x c) : Decidable (ProductLaws N k m p t x c) := by
  unfold ProductLaws; infer_instance

@[expose] def Metadata (N k m p : ℕ) (tables : Tables) (target : Character)
    (terms : Array ProductColumn) : Prop :=
  target.order ∣ m ∧ (∀ c ∈ terms, ∀ l ∈ c.labels, LabelLaws m l tables[l]!) ∧
    ∀ c ∈ terms, ProductLaws N k m p tables target c

/-- Check primitivity and exponent-table laws once per distinct label used by the accepted span. -/
def checkMetadata (N k m p : ℕ) (tables : Tables) (target : Character)
    (terms : Array ProductColumn) :
    Except String (PLift (Metadata N k m p tables target terms)) := do
  if hd : target.order ∣ m then
    let labels := (terms.toList.flatMap ProductColumn.labels).eraseDups
    if hl : ∀ l ∈ labels, LabelLaws m l tables[l]! then
      if hc : ∀ c ∈ terms, ProductLaws N k m p tables target c then
        return ⟨hd, fun c h l h' ↦ hl l (by
          simp only [labels, List.mem_eraseDups, List.mem_flatMap]
          exact ⟨c, Array.mem_toList_iff.mpr h, h'⟩), hc⟩
  throw "invalid character or product label in the selected span"

end WeightTwoCusps.Eisenstein.CuspBasis.Search
