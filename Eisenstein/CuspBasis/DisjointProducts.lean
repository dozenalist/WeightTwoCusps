module

public import Eisenstein.CuspProduct.Combination
public import Eisenstein.Tactic.ProductModularity
public import Eisenstein.Tactic.ProductCoefficient
public import Eisenstein.CuspBasis.QuadraticPrefix

/-! # Checking product columns with disjoint cusp supports -/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup TauCeti.EisensteinSeries DirichletCharacter
open scoped ModularForm
namespace WeightTwoCusps.Eisenstein

def factorIndex (N : ℕ) {u v : ℕ} (k t : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (hα : α.IsPrimitive) (hβ : β.IsPrimitive)
    (hp : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (hd : (t : ℕ) * (u*v) ∣ N) :
    CharIndex N (k : ℕ) where
  u := u
  v := v
  t := t
  psi := β
  phi := α
  psi_primitive := hβ
  phi_primitive := hα
  «parity» := by simpa using hp
  level_dvd := hd

theorem indexProductCharacter {N k l : ℕ} [NeZero N] (a : CharIndex N k) (b : CharIndex N l)
    (χ : DirichletCharacter ℂ N) (h : ∀ i : Fin N, i.val.Coprime N →
      a.psi (i.val : ZMod a.u) * a.phi (i.val : ZMod a.v) *
        (b.psi (i.val : ZMod b.u) * b.phi (i.val : ZMod b.v)) = χ (i.val : ZMod N)) :
    indexCharacter a * indexCharacter b = χ := by
  apply MulChar.ext
  intro x
  simp only [indexCharacter, MulChar.mul_apply, changeLevel_eq_cast_of_dvd, ZMod.cast_eq_val]
  simpa only [ZMod.natCast_zmod_val] using
    h ⟨(x : ZMod N).val, ZMod.val_lt _⟩ (ZMod.val_coe_unit_coprime x)

open Tactic in
/-- Check all residue rows in the integers with one finite decision. -/
theorem characterProductOfSigns {N u v u' v' : ℕ}
    {α : DirichletCharacter ℂ v} {β : DirichletCharacter ℂ u}
    {α' : DirichletCharacter ℂ v'} {β' : DirichletCharacter ℂ u'}
    {χ : DirichletCharacter ℂ N} {xs ys xs' ys' zs : List ℕ}
    (hα : ∀ n : ℕ, α n = (residueSign v xs n : ℂ))
    (hβ : ∀ n : ℕ, β n = (residueSign u ys n : ℂ))
    (hα' : ∀ n : ℕ, α' n = (residueSign v' xs' n : ℂ))
    (hβ' : ∀ n : ℕ, β' n = (residueSign u' ys' n : ℂ))
    (hχ : ∀ n : ℕ, χ n = (residueSign N zs n : ℂ))
    (test : ∀ i : Fin N, i.val.Coprime N →
      residueSign u ys i * residueSign v xs i * (residueSign u' ys' i * residueSign v' xs' i) =
        residueSign N zs i) :
    ∀ i : Fin N, i.val.Coprime N → β (i.val : ZMod u) * α (i.val : ZMod v) *
      (β' (i.val : ZMod u') * α' (i.val : ZMod v')) = χ (i.val : ZMod N) := by
  intro i h
  rw [hα, hβ, hα', hβ', hχ]
  exact_mod_cast test i h

open Tactic in
theorem characterParityOfSigns {u v : ℕ} [NeZero u] [NeZero v] {k : ℕ}
    {α : DirichletCharacter ℂ v} {β : DirichletCharacter ℂ u} {xs ys : List ℕ}
    (hα : ∀ n : ℕ, α n = (residueSign v xs n : ℂ))
    (hβ : ∀ n : ℕ, β n = (residueSign u ys n : ℂ))
    (test : residueSign u ys (-1 : ZMod u).val * residueSign v xs (-1 : ZMod v).val =
      (-1 : ℤ) ^ k) : β (-1) * α (-1) = (-1 : ℂ)^k := by
  simpa [← hα, ← hβ] using congrArg (Int.cast : ℤ → ℂ) test

theorem disjointColumnMember {N w u v u' v' : ℕ} [NeZero N] [NeZero u] [NeZero v]
    [NeZero u'] [NeZero v'] {k l t s : ℕ+} {α : DirichletCharacter ℂ v}
    {β : DirichletCharacter ℂ u} {α' : DirichletCharacter ℂ v'} {β' : DirichletCharacter ℂ u'}
    {χ : DirichletCharacter ℂ N} (hw : ((k : ℕ) : ℤ) + (l : ℕ) = w)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hl : 3 ≤ ((l : ℕ) : ℤ))
    (ha : α.IsPrimitive) (hb : β.IsPrimitive) (ha' : α'.IsPrimitive) (hb' : β'.IsPrimitive)
    (hp : β (-1) * α (-1) = (-1 : ℂ)^(k : ℕ)) (hp' : β' (-1) * α' (-1) = (-1 : ℂ)^(l : ℕ))
    (hd : (t : ℕ) * (u*v) ∣ N) (hd' : (s : ℕ) * (u'*v') ∣ N)
    (hchar : ∀ i : Fin N, i.val.Coprime N → β (i.val : ZMod u) * α (i.val : ZMod v) *
      (β' (i.val : ZMod u') * α' (i.val : ZMod v')) = χ (i.val : ZMod N))
    (hs : DisjointCuspSupports (factorIndex N k t α β ha hb hp hd)
      (factorIndex N l s α' β' ha' hb' hp' hd')) :
    ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) =
      productColumn w 1 (productFactor k α β t) (productFactor l α' β' s) := by
  let a := factorIndex N k t α β ha hb hp hd
  let b := factorIndex N l s α' β' ha' hb' hp' hd'
  rw [← hw, productColumn_one]
  refine ⟨productCuspFormAtCharacter a b χ (indexProductCharacter a b χ hchar) hk hl
    (product_mem_cuspFormSubmodule_of_supports a b hk hl hs), ?_⟩
  funext z
  rw [productCuspFormAtCharacter_apply, Pi.mul_apply,
    productFactor_eq_raised k α β t hk hd hp ha, productFactor_eq_raised l α' β' s hl hd' hp' ha',
    CharIndex.form_def, CharIndex.form_def]
  rfl

theorem memberNil {N : ℕ} {w : ℤ} (χ : DirichletCharacter ℂ N) :
    ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = productCombination [] := ⟨0,rfl⟩

theorem memberCons {N : ℕ} {w : ℤ} {χ : DirichletCharacter ℂ N} {s : ℂ} {F : ℍ → ℂ}
    {ts : List (ℂ × (ℍ → ℂ))}
    (h : ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = F)
    (ht : ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = productCombination ts) :
    ∃ f : cuspFormsWithCharacter w χ, (f.val : ℍ → ℂ) = productCombination ((s,F) :: ts) := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, hg⟩ := ht
  exact ⟨s • f + g, by change s • (f.val : ℍ → ℂ) + ⇑g.val = _; rw [hg]; rfl⟩

end WeightTwoCusps.Eisenstein

end

public meta section
namespace WeightTwoCusps.Eisenstein

macro "cusp_character_signs" : tactic => `(tactic| first
  | exact Tactic.principal_sign _
  | exact Tactic.exponent_sign _ _ _)

macro "cusp_index_character" : tactic => `(tactic| first
  | (apply characterProductOfSigns
     all_goals first | cusp_character_signs | decide +kernel)
  | (
  intro i hi
  fin_cases i <;> norm_num [characterOfExponents_apply_table, Tactic.modOne_apply,
    stdAddChar_two, List.getD, ZMod.val_one_eq_one_mod, ZMod.val_natCast, ZMod.val_ofNat] at *
  done))

macro "cusp_factor_primitive" : tactic => `(tactic| first
  | assumption
  | exact DirichletCharacter.isPrimitive_one_level_one
  | exact primitive_of_kernel (CharacterKernel.ofExponents _) (by decide +kernel))

macro "cusp_factor_parity" : tactic => `(tactic| first
  | assumption
  | (apply characterParityOfSigns
     all_goals first | cusp_character_signs | decide +kernel)
  | (norm_num [Tactic.modOne_apply, characterOfExponents_apply_table, stdAddChar_two,
      List.getD, ZMod.val_natCast, ZMod.val_ofNat] <;> done))

macro "cusp_disjoint_column" : tactic => `(tactic| (
  apply disjointColumnMember
  case hw => decide
  case hk => decide
  case hl => decide
  case hd => decide
  case hd' => decide
  case ha => cusp_factor_primitive
  case hb => cusp_factor_primitive
  case ha' => cusp_factor_primitive
  case hb' => cusp_factor_primitive
  case hp => cusp_factor_parity
  case hp' => cusp_factor_parity
  case hchar => cusp_index_character
  case hs => decide +kernel))

macro "cusp_disjoint_members" : tactic => `(tactic| (
  repeat' first | assumption | apply memberCons | exact memberNil _ | cusp_disjoint_column
  done))

end WeightTwoCusps.Eisenstein
