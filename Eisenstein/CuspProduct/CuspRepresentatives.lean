module

public import Dimension.Character.BoundaryValues
public import Eisenstein.CuspProduct.Combination

/-! # Checking a product sum on representatives of the singular cusps

The certificate specifies integral matrices at which the constants of the entire
sum cancel. Coverage of all singular cusps is a finite calculation modulo the
level, including for nontrivial nebentypus.
-/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane

namespace WeightTwoCusps.Eisenstein

open CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℤ}

private theorem singularAt_of_boundaryValues_ne_zero (f : modFormCharSpace k χ.toUnitHom)
    (g : SL(2, ℤ)) (hg : boundaryValues f g ≠ 0) : singularAt χ g := by
  have h := (isBoundaryData_boundaryValues f).admissible_of_ne_zero g hg
  rw [← inv_inv g, singularAt_iff_parabolic]
  intro j hj
  exact congrArg Units.val (show χ.toUnitHom ((Gamma0Map N).toHomUnits ⟨_, hj⟩) = 1 from
    h (mem_cycleInertia.mpr ⟨j, ⟨_, hj⟩, by simp, rfl⟩))

omit [NeZero N] in
private theorem columnGcd_intCast (z : ℤ) :
    columnGcd N (z : ZMod N) = z.natAbs.gcd N := by
  have hn (n : ℕ) : columnGcd N (n : ZMod N) = n.gcd N := by
    rw [columnGcd, ZMod.val_natCast, ← Nat.gcd_rec, Nat.gcd_comm]
  cases z with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, Int.natAbs_natCast] using hn n
  | negSucc n =>
    have h := columnGcd_unit_mul N (-1) ((n + 1 : ℕ) : ZMod N)
    simpa only [Units.val_neg, Units.val_one, neg_one_mul, Int.cast_negSucc,
      Int.natAbs_negSucc, Nat.cast_add, Nat.cast_one] using h.trans (hn (n + 1))

/-- At the cusp represented by `γ`, a nonzero constant forces the character
conductor to divide `N / gcd(d,N/d)`, including `d = N` at infinity. -/
theorem conductor_dvd_of_constantTermAt_ne_zero (f : modFormCharSpace k χ.toUnitHom)
    (γ : SL(2, ℤ)) (h : ModularForm.constantTermAt γ f.val ≠ 0) :
    let d := (γ 1 0).natAbs.gcd N
    χ.conductor ∣ N / d.gcd (N / d) := by
  have hs := (singularAt_iff χ γ⁻¹).mp (singularAt_of_boundaryValues_ne_zero f γ⁻¹
    (by simpa only [boundaryValues, inv_inv] using h))
  simpa only [columnGcd_intCast, SL2_inv_expl, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.natAbs_neg] using hs

/-- A finite coverage test for analytic cusp matrices `R i`. In the
inverse-matrix coordinate, a primitive column `(a,c)` is equivalent to a
representative by unit scaling and translation. Only denominators with trivial
character on the cusp stabilizer need a representative. -/
def CoversSingularCusps {ι : Type*} (K : CharacterKernel χ) (R : ι → SL(2, ℤ)) : Prop :=
  ∀ a c : ZMod N, a.val.Coprime (columnGcd N c) →
    trivialOnReductionKernel K.contains (N / (columnGcd N c).gcd (N / columnGcd N c)) = true →
    ∃ (i : ι) (j : ZMod N) (u : (ZMod N)ˣ),
      a = u * (((R i) 1 1 : ZMod N) + j * (-((R i) 1 0 : ZMod N))) ∧
      c = u * (-((R i) 1 0 : ZMod N))

/-- For a modular form of the target character, cancellation at the supplied
representatives is necessary and sufficient for cuspidality. -/
theorem mem_cuspFormSubmodule_iff_representatives {ι : Type*} (K : CharacterKernel χ)
    (R : ι → SL(2, ℤ)) (hR : CoversSingularCusps K R) (f : modFormCharSpace k χ.toUnitHom) :
    f.val ∈ ModularForm.cuspFormSubmodule (Gamma1 N) k ↔
      ∀ i, ModularForm.constantTermAt (R i) f.val = 0 := by
  rw [ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero]
  refine ⟨fun h i ↦ h (R i), fun h γ ↦ ?_⟩
  by_contra hn
  let g := γ⁻¹
  have hg : boundaryValues f g ≠ 0 := by simpa only [boundaryValues, g, inv_inv] using hn
  have hs := (singularAt_iff χ g).mp (singularAt_of_boundaryValues_ne_zero f g hg)
  let d := columnGcd N (g 1 0 : ZMod N)
  have hd : d.gcd (N / d) ∣ N := (Nat.gcd_dvd_left ..).trans (Nat.gcd_dvd_right ..)
  have hcol : (g 0 0 : ZMod N).val.Coprime d := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    simpa only [d, columnReduction, ZMod.castHom_apply, ZMod.cast_eq_val] using
      (show IsUnit (columnReduction N (g 1 0 : ZMod N) (g 0 0 : ZMod N)) from
        (columnUnit N g).isUnit)
  obtain ⟨i, j, u, ha, hc⟩ := hR _ _ hcol
    ((trivialOnReductionKernel_iff K (Nat.div_dvd_of_dvd hd)).mpr hs)
  have hcls := (gamma0_cusp_eq_iff N g (R i)⁻¹).mpr
    ⟨(j.val : ℤ), u, by simpa [SL2_inv_expl] using ha, by simpa [SL2_inv_expl] using hc⟩
  obtain ⟨n, δ, heq⟩ := cycleClass_eq_iff.mp hcls.symm
  apply hg
  rw [heq, isBoundaryData_boundaryValues f n (R i)⁻¹ δ]
  simp only [boundaryValues, inv_inv, h, mul_zero]

/-- The boundary row of a GP vector in its original product and coefficient order. -/
theorem constantTermAt_modularProductSum (γ : SL(2, ℤ))
    (ts : List (ℂ × ModularForm (Gamma1 N) k)) :
    ModularForm.constantTermAt γ (modularProductSum ts) =
      (ts.map fun t ↦ t.1 * ModularForm.constantTermAt γ t.2).sum := by
  induction ts with
  | nil => exact map_zero _
  | cons t ts ih =>
    change ModularForm.constantTermAt γ (t.1 • t.2 + modularProductSum ts) = _
    rw [map_add, map_smul, ih]
    rfl

/-- Bundle a weighted product sum after checking its constants at the
representatives in a finite cusp coverage certificate. -/
def cuspFormOfProductSumAtRepresentatives {ι : Type*} (K : CharacterKernel χ)
    (R : ι → SL(2, ℤ)) (hR : CoversSingularCusps K R)
    (ts : List (ℂ × ModularForm (Gamma1 N) k))
    (hχ : modularProductSum ts ∈ modFormCharSpace k χ.toUnitHom)
    (hc : ∀ i, (ts.map fun t ↦ t.1 * ModularForm.constantTermAt (R i) t.2).sum = 0) :
    cuspFormsWithCharacter k χ :=
  cuspFormOfProductSum χ ts hχ
    ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero _).mp
      ((mem_cuspFormSubmodule_iff_representatives K R hR ⟨_, hχ⟩).mpr
        (fun i ↦ (constantTermAt_modularProductSum (R i) ts).trans (hc i))))

@[simp] theorem cuspFormOfProductSumAtRepresentatives_coe {ι : Type*}
    (K : CharacterKernel χ) (R : ι → SL(2, ℤ)) (hR : CoversSingularCusps K R)
    (ts : List (ℂ × ModularForm (Gamma1 N) k)) (hχ hc) :
    ((cuspFormOfProductSumAtRepresentatives K R hR ts hχ hc).val : ℍ → ℂ) =
      productCombination (ts.map fun t ↦ (t.1, (t.2 : ℍ → ℂ))) :=
  cuspFormOfProductSum_coe χ ts _ _

end WeightTwoCusps.Eisenstein
