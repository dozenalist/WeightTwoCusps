module

public import Dimension.Character.Arithmetic
public import Dimension.Character.Space
public import Dimension.Character.Cyclotomic
public import Dimension.Character.FiniteSubgroups
public import Dimension.Character.Periods
public import Dimension.Character.Specializations
import Mathlib.Tactic

/-! # Computable analytic dimensions in weight two at every level and character -/

@[expose] public section
open scoped MatrixGroups

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem finrank_weightTwo_of_ker_eq (α β : (ZMod N)ˣ →* ℂˣ) (h : α.ker = β.ker) :
    Module.finrank ℂ (cuspFormCharSpace 2 α) = Module.finrank ℂ (cuspFormCharSpace 2 β) := by
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_ker_eq α β h
  exact finrank_weightTwo_galois σ α β hσ

/-- A finite table for the units on which the character has value one. -/
@[macro_inline] def kernelUnits (K : CharacterKernel χ) : Finset (ZMod N)ˣ :=
  Finset.univ.filter fun u ↦ K.contains u

open Classical in
theorem kernelUnits_eq (K : CharacterKernel χ) :
    kernelUnits K = (χ.toUnitHom.ker : Set (ZMod N)ˣ).toFinset := by
  ext u
  simp only [kernelUnits, Finset.mem_filter, Finset.mem_univ, true_and, K.mem_iff,
    Set.mem_toFinset, SetLike.mem_coe, MonoidHom.mem_ker]
  exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩

def generatedGenus (s : Finset (ZMod N)ˣ) : ℕ :=
  letI := generatedMembership s
  genus (intermediateSubgroup (Subgroup.closure (s : Set (ZMod N)ˣ)))

def generatedIndex (s : Finset (ZMod N)ˣ) : ℕ :=
  letI := generatedMembership s
  Fintype.card ((ZMod N)ˣ ⧸ Subgroup.closure (s : Set (ZMod N)ˣ))

theorem generatedGenus_eq (s : Finset (ZMod N)ˣ) (hs : -1 ∈ s) :
    (generatedGenus s : ℤ) = generatedDimension 2 s := by
  letI := generatedMembership s
  exact congrArg (Nat.cast : ℕ → ℤ)
    (finrank_intermediate_genus (Subgroup.closure (s : Set (ZMod N)ˣ))
      (Subgroup.subset_closure hs)).symm

theorem generatedIndex_eq (s : Finset (ZMod N)ˣ) :
    generatedIndex s = (Subgroup.closure (s : Set (ZMod N)ˣ)).index := by
  letI := generatedMembership s
  exact Nat.card_eq_fintype_card.symm

/-- Invert a subgroup statistic above the supplied kernel table. -/
def invertKernel (t : Finset (ZMod N)ˣ) (f : Finset (ZMod N)ˣ → ℕ) : ℤ :=
  ∑ s ∈ Finset.Ici t, IncidenceAlgebra.mu ℤ t s * (f s : ℤ)

open Classical in
theorem invertKernel_index (K : CharacterKernel χ) :
    invertKernel (kernelUnits K) generatedIndex = kernelSum (fun _ ↦ 1) χ.toUnitHom.ker := by
  rw [invertKernel, kernelUnits_eq, kernelSum_eq_moebius]
  simp only [generatedIndex_eq, fixedSum_one]

open Classical in
theorem invertKernel_genus (K : CharacterKernel χ) (he : χ (-1) = 1) :
    invertKernel (kernelUnits K) generatedGenus = kernelMultiplicity 2 χ.toUnitHom.ker := by
  rw [invertKernel, kernelUnits_eq, kernelMultiplicity_eq_moebius]
  apply Finset.sum_congr rfl
  intro s hs
  have hneg : (-1 : (ZMod N)ˣ) ∈ χ.toUnitHom.ker := Units.ext he
  rw [generatedGenus_eq s (Finset.mem_Ici.mp hs (Set.mem_toFinset.mpr hneg))]

/-- The numerator isolates the dimension for a common kernel. The denominator counts
the characters with that kernel. All operations use finite groups and integers. -/
def weightTwoFromTable (contains : ZMod N → Bool) : ℕ :=
  if contains (-1) then
    if trivialOnReductionKernel contains 1 then ⌊formula 2 contains⌋₊
    else
      let t := Finset.univ.filter fun u : (ZMod N)ˣ ↦ contains u
      (invertKernel t generatedGenus / invertKernel t generatedIndex).toNat
  else 0

@[macro_inline] def weightTwoDim (K : CharacterKernel χ) : ℕ := weightTwoFromTable K.contains

theorem weightTwoDim_eq (K : CharacterKernel χ) :
    weightTwoDim K = if K.contains (-1) then
      if trivialOnReductionKernel K.contains 1 then ⌊formula 2 K.contains⌋₊
      else (invertKernel (kernelUnits K) generatedGenus / invertKernel (kernelUnits K) generatedIndex).toNat
    else 0 := rfl

/-- The analytic weight-two dimension is computable for every complex Dirichlet character
of every positive level from its finite kernel table. -/
theorem finrank_eq_weightTwoDim (K : CharacterKernel χ) :
    Module.finrank ℂ (cuspFormsWithCharacter 2 χ) = weightTwoDim K := by
  have hp : K.contains (-1) = true ↔ χ (-1) = 1 := K.mem_iff (-1 : (ZMod N)ˣ)
  by_cases he : χ (-1) = 1
  · simp only [weightTwoDim_eq, ite_eq_left (hp.mpr he)]
    by_cases ht : trivialOnReductionKernel K.contains 1 = true
    · rw [ite_eq_left ht]
      have hχ : χ = 1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
        (Nat.dvd_one.mp ((trivialOnReductionKernel_iff K (one_dvd _)).mp ht))
      subst χ
      exact finrank_eq_cuspDim_weightTwo_trivial K
    rw [ite_eq_right ht, invertKernel_genus K he, invertKernel_index,
      kernelMultiplicity, kernelSum_eq_count_mul _ χ.toUnitHom (fun β h ↦
        congrArg (Nat.cast : ℕ → ℤ) (finrank_weightTwo_of_ker_eq β χ.toUnitHom h)),
      Int.mul_ediv_cancel_left _ (kernelSum_one_pos χ.toUnitHom).ne', Int.toNat_natCast]
  · rw [weightTwoDim_eq, ite_eq_right (hp.not.mpr he)]
    exact finrank_cuspFormsWithCharacter_of_parity (by simpa using he)

end WeightTwoCusps.CharacterDimension
