module

public import Dimension.Character.OrbitLifts
public import Dimension.Character.Parabolic
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
import Mathlib.Tactic

/-! # Boundary data at the singular cusps

Use the inverse cusp matrix so that translation acts on the left, as in the
genus calculation. A constant term then transforms on the right by the inverse
diamond character. Choosing a representative gives one scalar per singular cusp.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Topology
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup ModularGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)

abbrev cuspCharacter := χ.toUnitHom.comp (Gamma0Map N).toHomUnits

def IsBoundaryData (B : SL(2, ℤ) → ℂ) : Prop :=
  ∀ (j : ℤ) (g : SL(2, ℤ)) (d : Gamma0 N),
    B (ModularGroup.T ^ j * g * d) = (cuspCharacter χ d⁻¹ : ℂ) * B g

abbrev admissibleOrbit (c : subgroupCusps (Gamma0 N)) :=
  cycleInertia (Gamma0Map N).toHomUnits ModularGroup.T c.out.out ≤ χ.toUnitHom.ker

variable {χ}

omit [NeZero N] in
private theorem character_eq_of_factorizations {g : SL(2, ℤ)}
    (hg : cycleInertia (Gamma0Map N).toHomUnits ModularGroup.T g ≤ χ.toUnitHom.ker)
    {j l : ℤ} {a b : Gamma0 N}
    (h : ModularGroup.T ^ j * g * a = ModularGroup.T ^ l * g * b) :
    cuspCharacter χ a = cuspCharacter χ b := by
  have hd : ((a * b⁻¹ : Gamma0 N) : SL(2, ℤ)) = g⁻¹ * ModularGroup.T ^ (l - j) * g := by
    have h' := congrArg (fun x : SL(2, ℤ) ↦
      g⁻¹ * (ModularGroup.T ^ j)⁻¹ * x * (b : SL(2, ℤ))⁻¹) h
    convert h' using 1 <;> push_cast <;> group
  have hχ : cuspCharacter χ (a * b⁻¹) = 1 :=
    hg (mem_cycleInertia.mpr ⟨l - j, a * b⁻¹, hd, rfl⟩)
  simpa only [map_mul, map_inv, mul_inv_eq_one] using hχ

omit [NeZero N] in
/-- Extend arbitrary values at the chosen singular cusp representatives to a
covariant function on integral matrices. -/
theorem exists_boundaryData (v : {c // admissibleOrbit χ c} → ℂ) :
    ∃ B : SL(2, ℤ) → ℂ, IsBoundaryData χ B ∧
      ∀ c : {c // admissibleOrbit χ c}, B c.val.out.out = v c := by
  classical
  let C := subgroupCusps (Gamma0 N)
  let cls := cycleClass (Gamma0 N) ModularGroup.T
  let val (c : C) := if h : admissibleOrbit χ c then v ⟨c, h⟩ else 0
  have rel (g : SL(2, ℤ)) := cycleClass_eq_iff.mp (cycleClass_out (cls g))
  choose j a ha using rel
  let B (g : SL(2, ℤ)) := (cuspCharacter χ (a g)⁻¹ : ℂ) * val (cls g)
  have hB (c : C) (n : ℤ) (b : Gamma0 N) :
      B (ModularGroup.T ^ n * c.out.out * b) = (cuspCharacter χ b⁻¹ : ℂ) * val c := by
    let g := ModularGroup.T ^ n * c.out.out * b
    have hcg : cls g = c :=
      (cycleClass_eq_iff.mpr ⟨n, b, rfl⟩).symm.trans (cycleClass_out c)
    change (cuspCharacter χ (a g)⁻¹ : ℂ) * val (cls g) = _
    rw [hcg]
    by_cases hc : admissibleOrbit χ c
    · have h := ha g
      change g = ModularGroup.T ^ j g * (cls g).out.out * a g at h
      rw [hcg] at h
      rw [map_inv, character_eq_of_factorizations hc h.symm, map_inv]
    · simp only [val, dite_eq_right hc, mul_zero]
  refine ⟨B, ?_, fun c ↦ ?_⟩
  · intro n g b
    have h := ha g
    change g = ModularGroup.T ^ j g * (cls g).out.out * a g at h
    have hg : ModularGroup.T ^ n * g * b =
        ModularGroup.T ^ (n + j g) * (cls g).out.out * (a g * b : Gamma0 N) := by
      nth_rw 1 [h]
      rw [zpow_add, Subgroup.coe_mul]
      group
    rw [hg, hB]
    simp [B, mul_assoc]
  · simpa only [val, dite_eq_left c.property, zpow_zero, one_mul, Subgroup.coe_one, mul_one,
      inv_one, map_one, Units.val_one] using hB c.val 0 1

omit [NeZero N] in
/-- A nonzero boundary value forces the stabilizer to lie in the kernel. -/
theorem IsBoundaryData.admissible_of_ne_zero {B : SL(2, ℤ) → ℂ} (hB : IsBoundaryData χ B)
    (g : SL(2, ℤ)) (hg : B g ≠ 0) :
    cycleInertia (Gamma0Map N).toHomUnits ModularGroup.T g ≤ χ.toUnitHom.ker := by
  intro v hv
  obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
  have hfix : ModularGroup.T ^ j * g * (d⁻¹ : Gamma0 N) = g := by
    simp only [Subgroup.coe_inv, hd]
    group
  have h := hB j g d⁻¹
  rw [hfix, inv_inv] at h
  exact Units.ext ((mul_right_cancel₀ hg) (h.symm.trans (one_mul _).symm))

/-- Boundary values of an analytic character form in the inverse-matrix coordinate. -/
def boundaryValues {k : ℤ} (f : modFormCharSpace k χ.toUnitHom) (g : SL(2, ℤ)) : ℂ :=
  ModularForm.constantTermAt g⁻¹ f.val

theorem isBoundaryData_boundaryValues {k : ℤ} (f : modFormCharSpace k χ.toUnitHom) :
    IsBoundaryData χ (boundaryValues f) := by
  intro j g d
  let δ := d⁻¹
  have hslash := (mem_modFormCharSpace_iff_nebentypus _ _ _).mp f.property δ
  simp only [boundaryValues, mul_inv_rev, ← mul_assoc, ← zpow_neg,
    ModularForm.constantTermAt_mul_T_zpow]
  let b := (cuspCharacter χ δ : ℂ)
  have hf : ⇑(ModularForm.translate f.val (mapGL ℝ ((δ : SL(2, ℤ)) * g⁻¹))) =
      b • ⇑(ModularForm.translate f.val (mapGL ℝ g⁻¹)) := by
    rw [ModularForm.coe_translate, ModularForm.coe_translate, map_mul,
      SlashAction.slash_mul, hslash, ModularForm.smul_slash]
    rw [σ_mapGL_real_eq_refl]
    rfl
  apply tendsto_nhds_unique (ModularForm.tendsto_translate_constantTermAt _ _)
  change Filter.Tendsto
    (⇑(ModularForm.translate f.val (mapGL ℝ ((δ : SL(2, ℤ)) * g⁻¹)))) _ _
  rw [hf]
  exact (ModularForm.tendsto_translate_constantTermAt g⁻¹ f.val).const_mul b

/-- Evaluate at one representative of each singular cusp. -/
def singularConstantTerms (k : ℤ) (χ : DirichletCharacter ℂ N) :
    modFormCharSpace k χ.toUnitHom →ₗ[ℂ] ({c // admissibleOrbit χ c} → ℂ) :=
  LinearMap.pi fun c ↦ (ModularForm.constantTermAt c.val.out.out⁻¹).comp
    (modFormCharSpace k χ.toUnitHom).subtype

theorem ker_singularConstantTerms (k : ℤ) (χ : DirichletCharacter ℂ N) :
    (singularConstantTerms k χ).ker = (cuspToModFormCharSpace k χ.toUnitHom).range := by
  ext f
  rw [LinearMap.mem_ker, TauCeti.mem_range_cuspToModFormCharSpace_iff_constantTermAt_eq_zero]
  constructor
  · intro hf γ
    let g := γ⁻¹
    let c := cycleClass (Gamma0 N) ModularGroup.T g
    have hB := isBoundaryData_boundaryValues f
    have hz : boundaryValues f c.out.out = 0 := by
      by_contra hn
      exact hn (congrFun hf ⟨c, hB.admissible_of_ne_zero c.out.out hn⟩)
    obtain ⟨j, d, hg⟩ := cycleClass_eq_iff.mp (cycleClass_out c)
    have hh := hB j c.out.out d
    rw [← hg, hz, mul_zero] at hh
    simpa only [boundaryValues, g, inv_inv] using hh
  · intro h
    exact funext fun c ↦ h c.val.out.out⁻¹

theorem singularCycleCount_T (K : CharacterKernel χ) :
    singularCycleCount T χ.toUnitHom.ker = cuspTerm K.contains := by
  rw [← card_singularCusps χ K]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro c
  let g := c.out.out
  have hc : cycleClass (Gamma0 N) T g = c := cycleClass_out c
  change cycleInertia (Gamma0Map N).toHomUnits T g ≤ χ.toUnitHom.ker ↔ singularCusp χ c
  rw [← hc, singularCusp_mk_iff, ← inv_inv g, singularAt_iff_parabolic]
  simp only [inv_inv]
  constructor
  · intro h j hj
    exact congrArg Units.val (show χ.toUnitHom ((Gamma0Map N).toHomUnits ⟨_, hj⟩) = 1 from
      h (mem_cycleInertia.mpr ⟨j, ⟨_, hj⟩, rfl, rfl⟩))
  · intro h v hv
    obtain ⟨j, d, hd, rfl⟩ := mem_cycleInertia.mp hv
    have hj := hd ▸ d.property
    have h' : d = ⟨_, hj⟩ := Subtype.ext hd
    exact Units.ext (h' ▸ h j hj)

end WeightTwoCusps.CharacterDimension
