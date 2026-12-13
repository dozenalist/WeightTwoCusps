module

public import Eisenstein.TorsionWeightOneRealization
public import Eisenstein.CuspBasis.Reconstruction
public import Eisenstein.CuspBasis.DisjointProducts
public import Eisenstein.CuspBasis.CharacterExponents

/-! # Certifying cuspidality by a Sturm comparison of the square -/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup
namespace WeightTwoCusps.Eisenstein.CuspBasis

variable {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem factorProduct_values {u v r s : ℕ} {β : DirichletCharacter ℂ u}
    {α : DirichletCharacter ℂ v} {δ : DirichletCharacter ℂ r} {γ : DirichletCharacter ℂ s}
    {hl : u*v ∣ N} {hr : r*s ∣ N}
    (he : raisedFactorCharacter β α hl * raisedFactorCharacter δ γ hr = χ) (i : Fin N)
    (hi : i.val.Coprime N) :
    β (i.val : ZMod u) * α (i.val : ZMod v) * (δ (i.val : ZMod r) * γ (i.val : ZMod s)) =
      χ (i.val : ZMod N) := by
  have h := DFunLike.congr_fun he (ZMod.unitOfCoprime i.val hi : ZMod N)
  simp only [raisedFactorCharacter, MulChar.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd] at h
  simpa only [ZMod.coe_unitOfCoprime, ZMod.cast_eq_val, ZMod.val_natCast_of_lt i.isLt] using h

def realizeNil : CharacterRealization k χ (productCombination []) := ⟨0, rfl⟩

def realizeCons {s : ℂ} {F : ℍ → ℂ} {ts : List (ℂ × (ℍ → ℂ))}
    (a : CharacterRealization k χ F) (b : CharacterRealization k χ (productCombination ts)) :
    CharacterRealization k χ (productCombination ((s,F) :: ts)) := by
  refine ⟨s • a.val + b.val, ?_⟩
  change ⇑(s • a.val.val + b.val.val) = s • F + productCombination ts
  rw [FunLike.coe_add, FunLike.coe_smul, a.property, b.property]

/-- As for all character forms, the Sturm test includes degree zero and the endpoint. -/
private theorem modular_eq_of_prefix (a b : modFormCharSpace k χ.toUnitHom) {p : ℕ}
    (hp : characterSturmBound k N < p)
    (he : first_coeffs p a.val = first_coeffs p b.val) : a = b := by
  apply sub_eq_zero.mp
  apply CharacterDimension.eq_zero_of_character_sturm (χ := χ)
  intro n hn
  rw [characterSturmBound_eq] at hp
  have hlt := hn.trans_lt hp
  change (qExpansion 1 ⇑(a.val - b.val)).coeff n = 0
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N), map_sub, sub_eq_zero]
  exact (qExpansion_coeff_eq_of_first_coeffs he n hlt).trans
    (qExpansion_coeff_eq_of_first_coeffs rfl n hlt).symm

/-- A checked cusp form with the same Sturm prefix realizes the given modular expression. -/
theorem memberOfCuspPrefix {F G : ℍ → ℂ} {count : ℕ} (a : CharacterRealization k χ F)
    (hg : ∃ g : cuspFormsWithCharacter k χ, (g.val : ℍ → ℂ) = G)
    (hc : characterSturmBound k N < count) (he : first_coeffs count F = first_coeffs count G) :
    ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = F := by
  obtain ⟨g, rfl⟩ := hg
  let C := cuspToModFormCharSpace (k : ℤ) χ.toUnitHom g
  have hC : (C.val : ℍ → ℂ) = (g.val : ℍ → ℂ) := by
    rw [show C.val = _ from coe_cuspToModFormCharSpace (k : ℤ) χ.toUnitHom g]
    rfl
  have eq : a.val = C := modular_eq_of_prefix _ _ hc (by rw [a.property, hC]; exact he)
  exact ⟨g, hC.symm.trans ((congrArg (fun z : modFormCharSpace k χ.toUnitHom ↦ (z.val : ℍ → ℂ))
    eq.symm).trans a.property)⟩

private theorem constantTerm_square {w l : ℤ} (hw : w + w = l)
    (a : ModularForm (Gamma1 N) w) (s : ModularForm (Gamma1 N) l)
    (hs : ⇑s = ⇑a * ⇑a) (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ModularForm.constantTermAt γ s = ModularForm.constantTermAt γ a * ModularForm.constantTermAt γ a := by
  subst l
  rw [show s = a.mul a from DFunLike.ext' (hs.trans (ModularForm.coe_mul ..).symm)]
  exact constantTermAt_mul γ a a

/-- A modular vector is cuspidal if its square agrees through the Sturm bound
with a cuspidal vector of twice the weight and the squared character. -/
theorem memberOfSquare {F G : ℍ → ℂ} {p : ℕ} (a : CharacterRealization k χ F)
    (hg : ∃ g : cuspFormsWithCharacter (k+k : ℕ) (χ*χ), (g.val : ℍ → ℂ) = G)
    (hp : characterSturmBound (k+k) N < p)
    (he : first_coeffs p (F * F) = first_coeffs p G) :
    ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = F := by
  obtain ⟨g, rfl⟩ := hg
  let S : modFormCharSpace ((k+k : ℕ) : ℤ) (χ*χ).toUnitHom := by
    rw [Nat.cast_add]
    exact ⟨a.val.val.mul a.val.val, mul_mem_modFormCharSpace a.val.property a.val.property⟩
  have hS : (S.val : ℍ → ℂ) = F * F := by
    change (fun z ↦ a.val.val z * a.val.val z) = _
    rw [a.property]
    rfl
  let C := cuspToModFormCharSpace ((k+k : ℕ) : ℤ) (χ*χ).toUnitHom g
  have hC : (C.val : ℍ → ℂ) = (g.val : ℍ → ℂ) := by
    rw [show C.val = (g.val : ModularForm (Gamma1 N) _) from coe_cuspToModFormCharSpace ..]
    rfl
  have eqSC : S = C := modular_eq_of_prefix S C hp (by rw [hS, hC]; exact he)
  have hzero := (TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero S).mp
    ⟨g, eqSC.symm⟩
  have hsquare (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
      ModularForm.constantTermAt γ S.val =
        ModularForm.constantTermAt γ a.val.val * ModularForm.constantTermAt γ a.val.val := by
    apply constantTerm_square (Nat.cast_add k k).symm
    rwa [a.property]
  obtain ⟨f, hf⟩ := (TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero a.val).mpr
    (fun γ ↦ (mul_self_eq_zero.mp ((hsquare γ).symm.trans (hzero γ))))
  refine ⟨f, ?_⟩
  simpa only [coe_cuspToModFormCharSpace, ModularFormClass.coe_modularForm] using
    (congrArg (fun z : modFormCharSpace k χ.toUnitHom ↦ (z.val : ℍ → ℂ)) hf).trans a.property

end WeightTwoCusps.Eisenstein.CuspBasis
