module

public import Dimension.Character.CuspStabilizer
public import Dimension.Character.Parabolic
public import Dimension.Character.OrbitLifts
import Mathlib.Tactic

/-! # Pairing local cusp residues by reflection -/

@[expose] public noncomputable section

open scoped MatrixGroups
open CongruenceSubgroup ModularGroup Matrix

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

/-- The contribution of a strict cusp inequality, multiplied by the chosen
clearing exponent. A trivial multiplier requires a full extra zero. -/
def cuspRemainder (m : ℕ) (s : ZMod N) : ℚ :=
  if s = 0 then m else (m : ℚ) * s.val / N

theorem cuspRemainder_add_neg (m : ℕ) (s : ZMod N) :
    cuspRemainder m s + cuspRemainder m (-s) =
      (m : ℚ) + if s = 0 then (m : ℚ) else 0 := by
  by_cases hs : s = 0
  · simp [cuspRemainder, hs]
  · have hN : (N : ℚ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    simp only [cuspRemainder, ite_eq_right hs, neg_ne_zero.mpr hs, ite_false,
      ZMod.neg_val, Nat.cast_sub (ZMod.val_lt s).le, add_zero]
    field_simp
    ring

/-- Complementary local exponents determine the total defect including
the singular cusps, also when a cusp is fixed by the reflection. -/
theorem sum_cuspRemainder_of_neg {I : Type*} [Fintype I] (m : ℕ) (s : I → ZMod N)
    (e : I ≃ I) (he : ∀ i, s (e i) = -s i) :
    2 * ∑ i, cuspRemainder m (s i) =
      (m : ℚ) * (Fintype.card I + (Nat.card {i // s i = 0} : ℚ)) := by
  classical
  have hsum := e.sum_comp (fun i ↦ cuspRemainder m (s i))
  have hz : (∑ i, if s i = 0 then (1 : ℚ) else 0) = (Nat.card {i // s i = 0} : ℚ) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    _ = (∑ i, cuspRemainder m (s i)) + ∑ i, cuspRemainder m (s (e i)) := by rw [hsum]; ring
    _ = ∑ i, ((m : ℚ) + m * (if s i = 0 then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he, cuspRemainder_add_neg]
      split <;> simp_all
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hz]; simp; ring

/-- The primitive positive translation in the stabilizer of the cusp γ∞. -/
def cuspTranslationWidth (N : ℕ) (γ : SL(2, ℤ)) : ℕ :=
  N / Nat.gcd N ((γ 1 0).natAbs ^ 2)

def primitiveCuspTranslation (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) : Gamma0 N :=
  ⟨γ * T ^ (cuspTranslationWidth N γ : ℤ) * γ⁻¹,
    (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ _).mpr (dvd_refl _)⟩

/-- Singularity is detected on the single primitive positive translation. -/
theorem singularAt_iff_primitiveCuspTranslation (χ : DirichletCharacter ℂ N) (γ : SL(2, ℤ)) :
    singularAt χ γ⁻¹ ↔ χ (Gamma0Map N (primitiveCuspTranslation N γ)) = 1 := by
  rw [singularAt_iff_parabolic]
  constructor
  · exact fun h ↦ h _ (primitiveCuspTranslation N γ).property
  · intro h j hj
    obtain ⟨t, ht⟩ := (TauCeti.conj_T_zpow_mem_Gamma0_iff_width_dvd N γ _).mp hj
    have he : (⟨_, hj⟩ : Gamma0 N) = primitiveCuspTranslation N γ ^ t := by
      apply Subtype.ext
      change γ * T ^ j * γ⁻¹ = (γ * T ^ (cuspTranslationWidth N γ : ℤ) * γ⁻¹) ^ t
      rw [conj_zpow, ← _root_.zpow_mul, ht]
      rfl
    have hunit : χ.toUnitHom ((Gamma0Map N).toHomUnits (primitiveCuspTranslation N γ)) = 1 :=
      Units.ext h
    have hpow := congrArg Units.val (show χ.toUnitHom ((Gamma0Map N).toHomUnits (⟨_, hj⟩ : Gamma0 N)) = 1 by
      rw [he, map_zpow, map_zpow, hunit, _root_.one_zpow])
    exact hpow

/-- Conjugation by the determinant-minus-one diagonal matrix fixes the two
diagonal entries and changes the signs of the off-diagonal entries. -/
def reflectedMatrix (g : SL(2, ℤ)) : SL(2, ℤ) :=
  ⟨!![g 0 0, -g 0 1; -g 1 0, g 1 1], by
    have h := g.property
    rw [Matrix.det_fin_two] at h
    simpa [Matrix.det_fin_two] using h⟩

def cuspReflectionHom : SL(2, ℤ) →* SL(2, ℤ) where
  toFun := reflectedMatrix
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [reflectedMatrix]
  map_mul' g h := by
    apply Subtype.ext
    change (reflectedMatrix (g * h)).val = (reflectedMatrix g).val * (reflectedMatrix h).val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [reflectedMatrix, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring

theorem reflect_twice (g : SL(2, ℤ)) :
    cuspReflectionHom (cuspReflectionHom g) = g := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cuspReflectionHom, reflectedMatrix]

private theorem reflect_T : cuspReflectionHom T = T⁻¹ := by decide +revert

private theorem reflect_mem_Gamma0 (g : Gamma0 N) : cuspReflectionHom g ∈ Gamma0 N := by
  rw [Gamma0_mem]
  change ((-((g : SL(2, ℤ)) 1 0) : ℤ) : ZMod N) = 0
  simp [Gamma0_mem.mp g.property]

theorem reflect_cycle_eq {a b : SL(2, ℤ)}
    (h : cycleClass (Gamma0 N) T a = cycleClass (Gamma0 N) T b) :
    cycleClass (Gamma0 N) T (cuspReflectionHom a) =
      cycleClass (Gamma0 N) T (cuspReflectionHom b) := by
  obtain ⟨j, d, rfl⟩ := cycleClass_eq_iff.mp h
  apply cycleClass_eq_iff.mpr
  refine ⟨-j, ⟨_, reflect_mem_Gamma0 d⟩, ?_⟩
  rw [map_mul, map_mul, map_zpow, reflect_T, _root_.inv_zpow, _root_.zpow_neg]

/-- Reflection on the actual Γ₀ cusp set. -/
def cuspReflection (N : ℕ) [NeZero N] : subgroupCusps (Gamma0 N) ≃ subgroupCusps (Gamma0 N) := by
  let f (c : subgroupCusps (Gamma0 N)) := cycleClass (Gamma0 N) T (cuspReflectionHom c.out.out)
  have hm (g : SL(2, ℤ)) : f (cycleClass (Gamma0 N) T g) =
      cycleClass (Gamma0 N) T (cuspReflectionHom g) :=
    reflect_cycle_eq (cycleClass_out (cycleClass (Gamma0 N) T g))
  have hi c : f (f c) = c := by
    change f (cycleClass _ _ _) = _
    rw [hm, reflect_twice, cycleClass_out]
  exact ⟨f, f, hi, hi⟩

theorem cuspReflection_mk (g : SL(2, ℤ)) :
    cuspReflection N (cycleClass (Gamma0 N) T g) =
      cycleClass (Gamma0 N) T (cuspReflectionHom g) :=
  reflect_cycle_eq (cycleClass_out (cycleClass (Gamma0 N) T g))

private theorem reflect_width (g : SL(2, ℤ)) :
    cuspTranslationWidth N (cuspReflectionHom g) = cuspTranslationWidth N g := by
  simp [cuspTranslationWidth, cuspReflectionHom, reflectedMatrix]

private theorem reflect_primitive (g : SL(2, ℤ)) :
    (primitiveCuspTranslation N (cuspReflectionHom g) : SL(2, ℤ)) =
      (cuspReflectionHom (primitiveCuspTranslation N g))⁻¹ := by
  change cuspReflectionHom g * T ^ (cuspTranslationWidth N (cuspReflectionHom g) : ℤ) *
      (cuspReflectionHom g)⁻¹ = (cuspReflectionHom (g * T ^ (cuspTranslationWidth N g : ℤ) * g⁻¹))⁻¹
  rw [reflect_width, map_mul, map_mul, map_zpow, map_inv, reflect_T, _root_.inv_zpow]
  group

/-- Reflection inverts the primitive character multiplier. -/
theorem primitiveMultiplier_reflect (χ : DirichletCharacter ℂ N) (g : SL(2, ℤ)) :
    χ (Gamma0Map N (primitiveCuspTranslation N (cuspReflectionHom g))) =
      (χ (Gamma0Map N (primitiveCuspTranslation N g)))⁻¹ := by
  let t := primitiveCuspTranslation N g
  let t' : Gamma0 N := ⟨cuspReflectionHom t, reflect_mem_Gamma0 t⟩
  have he : primitiveCuspTranslation N (cuspReflectionHom g) = t'⁻¹ := Subtype.ext (reflect_primitive g)
  have hd : Gamma0Map N t' = Gamma0Map N t := by rw [Gamma0Map_apply, Gamma0Map_apply]; rfl
  have hd' : (Gamma0Map N).toHomUnits t' = (Gamma0Map N).toHomUnits t := Units.ext hd
  have hu := congrArg Units.val (show
      χ.toUnitHom ((Gamma0Map N).toHomUnits (primitiveCuspTranslation N (cuspReflectionHom g))) =
      (χ.toUnitHom ((Gamma0Map N).toHomUnits t))⁻¹ by rw [he, map_inv, map_inv, hd'])
  simpa only [Units.val_inv_eq_inv_val, MulChar.coe_toUnitHom, MonoidHom.coe_toHomUnits, t] using hu

local instance : Fintype (subgroupCusps (Gamma0 N)) := Fintype.ofFinite _

/-- Sum the strict cusp contributions from any exponents with the prescribed
primitive-translation eigenvalues. This includes the exponents `width * order`
obtained from the first nonzero Fourier coefficient of a reference form. -/
theorem sum_cuspRemainder_of_primitiveMultiplier (χ : DirichletCharacter ℂ N)
    (K : CharacterKernel χ) (m : ℕ) (s : subgroupCusps (Gamma0 N) → ℕ)
    (hs : ∀ g : SL(2, ℤ), jetRoot N ^ s (cycleClass (Gamma0 N) T g⁻¹) =
      χ (Gamma0Map N (primitiveCuspTranslation N g))) :
    2 * ∑ C, cuspRemainder m (s C : ZMod N) =
      (m : ℚ) * ((Nat.card (subgroupCusps (Gamma0 N)) : ℚ) + cuspTerm K.contains) := by
  classical
  have hζ : IsPrimitiveRoot (jetRoot N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hζ0 : jetRoot N ≠ 0 := Complex.exp_ne_zero _
  have hneg (C : subgroupCusps (Gamma0 N)) :
      (s (cuspReflection N C) : ZMod N) = -(s C : ZMod N) := by
    let g := C.out.out⁻¹
    have hC : cycleClass (Gamma0 N) T g⁻¹ = C := by simpa [g] using cycleClass_out C
    have h := hs (cuspReflectionHom g)
    rw [← map_inv, ← cuspReflection_mk, hC, primitiveMultiplier_reflect, ← hs g, hC] at h
    have hp : jetRoot N ^ (s (cuspReflection N C) + s C) = 1 := by
      rw [pow_add, h, inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
    exact (hζ.pow_eq_one_iff_dvd _).mp hp
  have hsing (C : subgroupCusps (Gamma0 N)) : (s C : ZMod N) = 0 ↔ singularCusp χ C := by
    let g := C.out.out⁻¹
    have hC : cycleClass (Gamma0 N) T g⁻¹ = C := by simpa [g] using cycleClass_out C
    rw [← hC, singularCusp_mk_iff, singularAt_iff_primitiveCuspTranslation, ← hs g,
      ZMod.natCast_eq_zero_iff, hζ.pow_eq_one_iff_dvd]
  have hcard : Nat.card {C : subgroupCusps (Gamma0 N) // (s C : ZMod N) = 0} =
      cuspTerm K.contains :=
    (Nat.card_congr (Equiv.subtypeEquivRight hsing)).trans (card_singularCusps χ K)
  simpa only [← Nat.card_eq_fintype_card, hcard] using
    sum_cuspRemainder_of_neg m (fun C ↦ (s C : ZMod N)) (cuspReflection N) hneg

end WeightTwoCusps.CharacterDimension
