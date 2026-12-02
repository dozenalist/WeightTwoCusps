module

public import TauCeti.NumberTheory.ModularForms.CharacterDecomp
public import TauCeti.NumberTheory.ModularForms.TrivialNebentypus
public import TauCeti.NumberTheory.ModularForms.SturmBound
public import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import Mathlib.Tactic

/-! # Intermediate congruence subgroups and character multiplicities -/

@[expose] public section
open Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ}

/-- The lower-right entry of an element of `Γ_H(N)` belongs to `H`. -/
def gammaH (H : Subgroup (ZMod N)ˣ) : Subgroup SL(2, ℤ) :=
  (H.comap (Gamma0Map N).toHomUnits).map (Gamma0 N).subtype

theorem gamma1_le_gammaH (H : Subgroup (ZMod N)ˣ) : Gamma1 N ≤ gammaH H := by
  intro g hg
  let x : Gamma0 N := ⟨g, Gamma1_in_Gamma0 N hg⟩
  refine ⟨x, ?_, rfl⟩
  change (Gamma0Map N).toHomUnits x ∈ H
  have hx : (Gamma0Map N).toHomUnits x = 1 :=
    Units.ext ((Gamma1_mem N g).mp hg).2.1
  rw [hx]
  exact H.one_mem

instance [NeZero N] (H : Subgroup (ZMod N)ˣ) : (gammaH H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (gamma1_le_gammaH H)

/-- Forms fixed by the diamond operators indexed by `H`. -/
noncomputable def fixedDiamond (k : ℤ) (H : Subgroup (ZMod N)ˣ) :
    Submodule ℂ (CuspForm (Gamma1 N) k) :=
  ⨅ u : H, Module.End.eigenspace (diamondOpCuspHom k u.val) 1

theorem mem_fixedDiamond (k : ℤ) (H : Subgroup (ZMod N)ˣ) (f : CuspForm (Gamma1 N) k) :
    f ∈ fixedDiamond k H ↔ ∀ u ∈ H, diamondOpCusp k u f = f := by
  simp [fixedDiamond, Submodule.mem_iInf]

theorem fixedDiamond_eq_range [NeZero N] (k : ℤ) (H : Subgroup (ZMod N)ˣ) :
    fixedDiamond k H = LinearMap.range
      (CuspForm.restrictₗ k ℂ (Subgroup.map_mono (f := mapGL ℝ) (gamma1_le_gammaH H))) := by
  ext f
  rw [mem_fixedDiamond, CuspForm.mem_range_restrictₗ_iff _ Subgroup.IsArithmetic.isCusp_of_isCusp]
  constructor
  · rintro h _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
    exact (coe_diamondOpCusp k _ g rfl f).symm.trans
      (congrArg DFunLike.coe (h _ hg))
  · intro h u hu
    obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) u
    apply DFunLike.coe_injective
    rw [coe_diamondOpCusp k u g hg]
    exact h _ ⟨_, ⟨g, (show (Gamma0Map N).toHomUnits g ∈ H from hg ▸ hu), rfl⟩, rfl⟩

theorem finrank_fixedDiamond [NeZero N] (k : ℤ) (H : Subgroup (ZMod N)ˣ) :
    Module.finrank ℂ (fixedDiamond k H) = Module.finrank ℂ (CuspForm (gammaH H) k) := by
  rw [fixedDiamond_eq_range]
  exact (LinearEquiv.ofInjective _ (CuspForm.restrictₗ_injective _ _ _)).finrank_eq.symm

theorem charSpace_le_fixedDiamond (k : ℤ) (H : Subgroup (ZMod N)ˣ)
    (β : (ZMod N)ˣ →* ℂˣ) (hβ : H ≤ β.ker) : cuspFormCharSpace k β ≤ fixedDiamond k H := by
  intro f hf
  apply (mem_fixedDiamond k H f).mpr
  intro u hu
  rw [diamondOpCusp_apply_of_mem_cuspFormCharSpace k β u hf,
    show β u = 1 from hβ hu, Units.val_one, one_smul]

/-- Restriction to `Γ_H(N)` selects precisely the characters that are trivial on `H`. -/
theorem fixedDiamond_eq_iSup (k : ℤ) (H : Subgroup (ZMod N)ˣ) :
    fixedDiamond k H = ⨆ β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}, cuspFormCharSpace k β.val := by
  apply le_antisymm
  · have hinv (u : (ZMod N)ˣ) (f : CuspForm (Gamma1 N) k) (hf : f ∈ fixedDiamond k H) :
        diamondOpCuspHom k u f ∈ fixedDiamond k H := by
      apply (mem_fixedDiamond k H _).mpr
      intro v hv
      simp only [diamondOpCuspHom_apply]
      rw [← LinearMap.comp_apply, ← diamondOpCusp_mul, mul_comm, diamondOpCusp_mul,
        LinearMap.comp_apply, (mem_fixedDiamond k H f).mp hf v hv]
    rw [← iSup_inf_cuspFormCharSpace_of_invariant k _ hinv]
    apply iSup_le
    intro β f hf
    by_cases h0 : f = 0
    · simpa only [h0] using (Submodule.zero_mem _)
    have hβ : H ≤ β.ker := by
      intro u hu
      apply Units.ext
      apply smul_left_injective ℂ h0
      change (β u : ℂ) • f = (1 : ℂ) • f
      rw [← diamondOpCusp_apply_of_mem_cuspFormCharSpace k β u hf.2,
        (mem_fixedDiamond k H f).mp hf.1 u hu, one_smul]
    exact (le_iSup (fun b : {b : (ZMod N)ˣ →* ℂˣ // H ≤ b.ker} ↦ cuspFormCharSpace k b.val)
      ⟨β, hβ⟩) hf.2
  · exact iSup_le fun β ↦ charSpace_le_fixedDiamond k H β.val β.property

open Classical in
/-- The analytic dimension at an intermediate group counts each allowed multiplicity once. -/
theorem finrank_gammaH_eq_sum [NeZero N] (k : ℤ) (H : Subgroup (ZMod N)ˣ) :
    Module.finrank ℂ (CuspForm (gammaH H) k) =
      ∑ β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}, Module.finrank ℂ (cuspFormCharSpace k β.val) := by
  let V (β : {β : (ZMod N)ˣ →* ℂˣ // H ≤ β.ker}) := cuspFormCharSpace k β.val
  have hi : iSupIndep V := (iSupIndep_cuspFormCharSpace k).comp Subtype.val_injective
  rw [← finrank_fixedDiamond, fixedDiamond_eq_iSup]
  change Module.finrank ℂ ↥(⨆ β, V β) = _
  rw [← DirectSum.range_coeLinearMap (A := V), ← (LinearEquiv.ofInjective (DirectSum.coeLinearMap V)
    hi.dfinsupp_lsum_injective).finrank_eq]
  exact Module.finrank_directSum ℂ (fun β ↦ ↥(V β))

/-- A cyclic quotient of order two has only two complex characters. -/
theorem eq_one_or_eq_of_quadratic {G : Type*} [Group G] (α β : G →* ℂˣ)
    (hne : α ≠ 1) (hsq : ∀ u, (α u : ℂ) ^ 2 = 1) (hle : α.ker ≤ β.ker) :
    β = 1 ∨ β = α := by
  obtain ⟨a, ha⟩ : ∃ a, (α a : ℂ) ≠ 1 := by
    by_contra! h
    exact hne (MonoidHom.ext fun u ↦ Units.ext (h u))
  have ha' := (sq_eq_one_iff.mp (hsq a)).resolve_left ha
  have hba : (β a : ℂ) ^ 2 = 1 := by
    have ha2 : a ^ 2 ∈ α.ker := by
      apply Units.ext
      simpa only [map_pow, Units.val_pow_eq_pow_val, Units.val_one] using hsq a
    simpa only [map_pow, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg Units.val (show β (a ^ 2) = 1 from hle ha2)
  have step (u : G) (hu : (α u : ℂ) ≠ 1) : β u = β a := by
    have h : α u = α a := Units.ext (((sq_eq_one_iff.mp (hsq u)).resolve_left hu).trans ha'.symm)
    have hker : u * a⁻¹ ∈ α.ker := by simp [MonoidHom.mem_ker, h]
    simpa [MonoidHom.mem_ker, mul_inv_eq_one] using hle hker
  rcases sq_eq_one_iff.mp hba with h | h
  · left
    ext u
    by_cases hu : (α u : ℂ) = 1
    · exact congrArg Units.val (show β u = 1 from hle (Units.ext hu))
    · exact (congrArg Units.val (step u hu)).trans h
  · right
    ext u
    by_cases hu : (α u : ℂ) = 1
    · exact (congrArg Units.val (show β u = 1 from hle (Units.ext hu))).trans hu.symm
    · exact ((congrArg Units.val (step u hu)).trans h).trans
        ((sq_eq_one_iff.mp (hsq u)).resolve_left hu).symm

theorem finrank_quadratic [NeZero N] (k : ℤ) (α : (ZMod N)ˣ →* ℂˣ) (hne : α ≠ 1)
    (hsq : ∀ u, (α u : ℂ) ^ 2 = 1) :
    Module.finrank ℂ (cuspFormCharSpace k α) =
      Module.finrank ℂ (CuspForm (gammaH α.ker) k) - Module.finrank ℂ (CuspForm (Gamma0 N) k) := by
  have hf : fixedDiamond k α.ker = cuspFormCharSpace k 1 ⊔ cuspFormCharSpace k α := by
    apply le_antisymm
    · rw [fixedDiamond_eq_iSup]
      apply iSup_le
      intro β
      rcases eq_one_or_eq_of_quadratic α β.val hne hsq β.property with h | h
      · rw [h]; exact le_sup_left
      · rw [h]; exact le_sup_right
    · exact sup_le (charSpace_le_fixedDiamond k _ 1 (by simp))
        (charSpace_le_fixedDiamond k _ α le_rfl)
  have hd := (iSupIndep_cuspFormCharSpace (N := N) k).pairwiseDisjoint hne.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq (cuspFormCharSpace (N := N) k 1)
    (cuspFormCharSpace k α)
  rw [← hf, finrank_fixedDiamond, hd.eq_bot, finrank_bot, add_zero,
    (TauCeti.cuspFormCharSpaceOneEquiv N k).finrank_eq] at h
  omega

end WeightTwoCusps.CharacterDimension
