module

public import Dimension.Character.Genus
public import Dimension.Character.Intermediate
public import Dimension.Character.Specializations

/-! # An executable analytic dimension theorem for quadratic characters in weight two -/

@[expose] public section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

noncomputable abbrev reducedKernelGroup (χ : DirichletCharacter ℂ N) : Subgroup SL(2, ZMod N) :=
  (gammaH χ.toUnitHom.ker).map (reduction N)

omit [NeZero N] in
theorem comap_reducedKernelGroup (χ : DirichletCharacter ℂ N) :
    (reducedKernelGroup χ).comap (reduction N) = gammaH χ.toUnitHom.ker := by
  apply Subgroup.comap_map_eq_self
  exact (CongruenceSubgroup.Gamma_le_Gamma1 N).trans (gamma1_le_gammaH _)

omit [NeZero N] in
theorem mem_gammaH_kernel_iff (K : CharacterKernel χ) (g : SL(2, ℤ)) :
    g ∈ gammaH χ.toUnitHom.ker ↔ (g 1 0 : ZMod N) = 0 ∧ K.contains (g 1 1) = true := by
  constructor
  · rintro ⟨δ, hδ, rfl⟩
    refine ⟨Gamma0_mem.mp δ.property, (K.mem_iff ((Gamma0Map N).toHomUnits δ)).mpr ?_⟩
    exact congrArg Units.val (show χ.toUnitHom ((Gamma0Map N).toHomUnits δ) = 1 from hδ)
  · rintro ⟨hg, hd⟩
    let δ : Gamma0 N := ⟨g, Gamma0_mem.mpr hg⟩
    exact ⟨δ, Units.ext ((K.mem_iff ((Gamma0Map N).toHomUnits δ)).mp hd), rfl⟩

omit [NeZero N] in
theorem mem_reducedKernelGroup (K : CharacterKernel χ) (A : SL(2, ZMod N)) :
    A ∈ reducedKernelGroup χ ↔ A 1 0 = 0 ∧ K.contains (A 1 1) = true := by
  obtain ⟨g, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A
  change g ∈ (reducedKernelGroup χ).comap (reduction N) ↔ _
  rw [comap_reducedKernelGroup]
  exact mem_gammaH_kernel_iff K g

/-- Tests on the bottom row give an executable presentation of the reduction image. -/
def kernelSubgroup (K : CharacterKernel χ) : Subgroup SL(2, ZMod N) where
  carrier := {A | A 1 0 = 0 ∧ K.contains (A 1 1) = true}
  one_mem' := (mem_reducedKernelGroup K 1).mp (reducedKernelGroup χ).one_mem
  mul_mem' {A B} ha hb := (mem_reducedKernelGroup K (A * B)).mp
    ((reducedKernelGroup χ).mul_mem ((mem_reducedKernelGroup K A).mpr ha)
      ((mem_reducedKernelGroup K B).mpr hb))
  inv_mem' {A} ha := (mem_reducedKernelGroup K A⁻¹).mp
    ((reducedKernelGroup χ).inv_mem ((mem_reducedKernelGroup K A).mpr ha))

instance (K : CharacterKernel χ) : DecidablePred (· ∈ kernelSubgroup K) :=
  fun A ↦ inferInstanceAs (Decidable (A 1 0 = 0 ∧ K.contains (A 1 1) = true))

theorem kernelSubgroup_eq (K : CharacterKernel χ) : kernelSubgroup K = reducedKernelGroup χ :=
  Subgroup.ext fun A ↦ (mem_reducedKernelGroup K A).symm

/-- The genus calculation uses only modular matrices and the supplied kernel predicate. -/
def kernelGenus (K : CharacterKernel χ) : ℕ := genus (kernelSubgroup K)

theorem finrank_kernel_weightTwo (K : CharacterKernel χ) (heven : χ (-1) = 1) :
    Module.finrank ℂ (CuspForm (gammaH χ.toUnitHom.ker) 2) = kernelGenus K := by
  rw [← comap_reducedKernelGroup χ, ← kernelSubgroup_eq K]
  apply finrank_weightTwo_comap
  change (-1 : SL(2, ℤ)) ∈ (kernelSubgroup K).comap (reduction N)
  rw [kernelSubgroup_eq, comap_reducedKernelGroup, mem_gammaH_kernel_iff K]
  have hm := (K.mem_iff (-1 : (ZMod N)ˣ)).mpr heven
  simpa [Matrix.one_apply] using (show True ∧ K.contains (-1) = true from ⟨trivial, hm⟩)

/-- All characters of order dividing two, including the principal and odd characters. -/
def quadraticCuspDim (K : CharacterKernel χ) : ℕ :=
  if K.contains (-1) then
    if trivialOnReductionKernel K.contains 1 then ⌊formula (N := N) 2 (fun _ ↦ true)⌋₊
    else kernelGenus K - ⌊formula (N := N) 2 (fun _ ↦ true)⌋₊
  else 0

theorem finrank_eq_quadraticCuspDim (K : CharacterKernel χ)
    (hsq : ∀ u : (ZMod N)ˣ, χ u ^ 2 = 1) :
    Module.finrank ℂ (cuspFormsWithCharacter 2 χ) = quadraticCuspDim K := by
  have ht : trivialOnReductionKernel K.contains 1 = true ↔ χ = 1 := by
    rw [trivialOnReductionKernel_iff K (one_dvd _), Nat.dvd_one,
      DirichletCharacter.eq_one_iff_conductor_eq_one]
  have hp := K.mem_iff (-1 : (ZMod N)ˣ)
  change K.contains (-1) = true ↔ χ (-1) = 1 at hp
  by_cases h : χ (-1) = 1
  · rw [quadraticCuspDim, ite_eq_left (hp.mpr h)]
    by_cases hone : χ = 1
    · rw [ite_eq_left (ht.mpr hone)]
      subst χ
      exact finrank_eq_cuspDim_weightTwo_trivial (CharacterKernel.trivial N)
    · rw [ite_eq_right (ht.not.mpr hone)]
      have hne : χ.toUnitHom ≠ 1 := by
        intro heq
        apply hone
        apply MulChar.equivToUnitHom.injective
        change χ.toUnitHom = (1 : DirichletCharacter ℂ N).toUnitHom
        rw [heq]
        ext u
        simp
      rw [cuspFormsWithCharacter, finrank_quadratic 2 χ.toUnitHom hne
        (fun u ↦ by simpa only [MulChar.coe_toUnitHom] using hsq u), finrank_kernel_weightTwo K h]
      congr 1
      rw [← (cuspFormsTrivialEquiv N 2).finrank_eq]
      exact finrank_eq_cuspDim_weightTwo_trivial (CharacterKernel.trivial N)
  · rw [quadraticCuspDim, ite_eq_right (hp.not.mpr h)]
    exact finrank_cuspFormsWithCharacter_of_parity (by simpa using h)

end WeightTwoCusps.CharacterDimension
