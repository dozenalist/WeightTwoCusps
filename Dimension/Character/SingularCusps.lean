module

public import Dimension.Character.Formula
public import Dimension.Gamma_0.CuspCount
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import Mathlib.Tactic

/-! # The conductor and the singular cusps of a character -/

@[expose] public noncomputable section
open scoped MatrixGroups
open CongruenceSubgroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

private theorem unit_reduction_iff {d : ℕ} (hd : d ∣ N) (u : (ZMod N)ˣ) :
    ZMod.unitsMap hd u = 1 ↔ (u : ZMod N).val ≡ 1 [MOD d] := by
  rw [Units.ext_iff, ZMod.unitsMap_val, Units.val_one, ZMod.cast_eq_val, ← Nat.cast_one]
  exact ZMod.natCast_eq_natCast_iff _ _ _

private theorem lower_coordinate_fixed (c : ZMod N) (u : (ZMod N)ˣ) :
    c = c * u ↔ (u : ZMod N).val ≡ 1 [MOD N / columnGcd N c] := by
  obtain ⟨d, hd, _, ⟨v, rfl⟩, hc⟩ := ZMod.eq_unit_mul_divisor c
  rw [hc, columnGcd_unit_mul, columnGcd_divisor N d hd, ← unit_reduction_iff (Nat.div_dvd_of_dvd hd),
    ← unit_mul_divisor_eq_iff N d hd]
  rw [mul_assoc, v.mul_right_inj, mul_comm (d : ZMod N), eq_comm]

omit [NeZero N] in
private theorem firstColumn_diamond (g : SL(2, ℤ)) (δ : Gamma0 N) (i : Fin 2) :
    ((g * (δ : SL(2, ℤ))⁻¹) i 0 : ZMod N) = (g i 0 : ZMod N) * Gamma0Map N δ := by
  rw [firstColumn_mul, Gamma0Map_apply]
  simp [Gamma0_mem.mp δ.property]

/-- Work with the translation orbit before adjoining the central sign. This retains
the stabilizer information needed for characters of either parity. -/
def fixesCuspLift (g : SL(2, ℤ)) (δ : Gamma0 N) : Prop :=
  (⟦(g : SL(2, ℤ) ⧸ Gamma1 N)⟧ : rawGamma1Cusps N) =
    ⟦((g * (δ : SL(2, ℤ))⁻¹) : SL(2, ℤ) ⧸ Gamma1 N)⟧

/-- The stabilizer of a cusp lift consists of units congruent to one modulo
`lcm(d,N/d)`, where `d` is the lower-coordinate gcd. -/
theorem fixesCuspLift_iff (g : SL(2, ℤ)) (δ : Gamma0 N) :
    let d := columnGcd N (g 1 0 : ZMod N)
    fixesCuspLift g δ ↔ (Gamma0Map N δ).val ≡ 1 [MOD d.lcm (N / d)] := by
  let c : ZMod N := g 1 0
  let d := columnGcd N c
  let u := (Gamma0Map N).toHomUnits δ
  have hup : columnReduction N c (g 0 0 : ZMod N) =
      columnReduction N c ((g 0 0 : ZMod N) * (u : ZMod N)) ↔
        (u : ZMod N).val ≡ 1 [MOD d] := by
    rw [map_mul, ← unit_reduction_iff (Nat.gcd_dvd_right c.val N)]
    change ((columnUnit N g : (ZMod d)ˣ) : ZMod d) = (columnUnit N g : ZMod d) *
      (ZMod.unitsMap (Nat.gcd_dvd_right c.val N) u : (ZMod d)ˣ) ↔ _
    rw [← Units.val_mul, Units.val_inj, eq_comm, mul_eq_left]
  change fixesCuspLift g δ ↔ (u : ZMod N).val ≡ 1 [MOD d.lcm (N / d)]
  rw [fixesCuspLift, rawGamma1Cusp_eq_iff, firstColumn_diamond, firstColumn_diamond]
  change (c = c * (u : ZMod N) ∧ columnReduction N c (g 0 0 : ZMod N) =
    columnReduction N c ((g 0 0 : ZMod N) * (u : ZMod N))) ↔ _
  rw [lower_coordinate_fixed, hup]
  exact ⟨fun h ↦ Nat.mod_lcm h.2 h.1, fun h ↦
    ⟨h.of_dvd (Nat.dvd_lcm_right _ _), h.of_dvd (Nat.dvd_lcm_left _ _)⟩⟩

def singularAt (χ : DirichletCharacter ℂ N) (g : SL(2, ℤ)) : Prop :=
  ∀ δ : Gamma0 N, fixesCuspLift g δ → χ (Gamma0Map N δ) = 1

theorem singularAt_iff (χ : DirichletCharacter ℂ N) (g : SL(2, ℤ)) :
    singularAt χ g ↔ χ.conductor ∣
      N / (columnGcd N (g 1 0 : ZMod N)).gcd (N / columnGcd N (g 1 0 : ZMod N)) := by
  let d := columnGcd N (g 1 0 : ZMod N)
  have hd : d ∣ N := Nat.gcd_dvd_right _ _
  have hdl : d.lcm (N / d) ∣ N := Nat.lcm_dvd hd (Nat.div_dvd_of_dvd hd)
  have he : N / d.gcd (N / d) = d.lcm (N / d) := by
    have heq : d.lcm (N / d) * d.gcd (N / d) = N := by
      rw [Nat.mul_comm, Nat.gcd_mul_lcm, Nat.mul_div_cancel' hd]
    exact (Nat.div_eq_of_eq_mul_left (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd (NeZero.pos N))) heq.symm)
  change singularAt χ g ↔ χ.conductor ∣ N / d.gcd (N / d)
  rw [he, ← DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hdl,
    DirichletCharacter.mem_conductorSet_iff, DirichletCharacter.factorsThrough_iff_ker_unitsMap hdl]
  constructor
  · intro h u hu
    obtain ⟨δ, rfl⟩ := Gamma0Map_toHomUnits_surjective (N := N) u
    exact Units.ext (h δ ((fixesCuspLift_iff g δ).mpr ((unit_reduction_iff hdl _).mp hu)))
  · intro h δ hδ
    exact congrArg Units.val (h ((unit_reduction_iff hdl ((Gamma0Map N).toHomUnits δ)).mpr
      ((fixesCuspLift_iff g δ).mp hδ)))

/-- A cusp is singular when the character is trivial on the stabilizer of a lift. -/
def singularCusp (χ : DirichletCharacter ℂ N) (C : subgroupCusps (Gamma0 N)) : Prop :=
  ∀ g : SL(2, ℤ), (⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧ : subgroupCusps (Gamma0 N)) = C → singularAt χ g

theorem singularCusp_mk_iff (χ : DirichletCharacter ℂ N) (g : SL(2, ℤ)) :
    singularCusp χ ⟦(g : SL(2, ℤ) ⧸ Gamma0 N)⟧ ↔ singularAt χ g := by
  refine ⟨fun h ↦ h g rfl, fun h b hb ↦ ?_⟩
  obtain ⟨_, u, _, hc⟩ := (gamma0_cusp_eq_iff N b g).mp hb
  rw [singularAt_iff, hc, columnGcd_unit_mul]
  exact (singularAt_iff χ g).mp h

/-- The cusp term in the executable formula counts the actual singular cusps for
every Dirichlet character, including characters induced from a lower modulus. -/
theorem card_singularCusps (χ : DirichletCharacter ℂ N) (K : CharacterKernel χ) :
    Nat.card {C : subgroupCusps (Gamma0 N) // singularCusp χ C} = cuspTerm K.contains := by
  classical
  let e := Equiv.ofBijective (gamma0CuspDataMap N) (gamma0CuspDataMap_bijective N)
  let P (x : Gamma0CuspData N) := trivialOnReductionKernel K.contains (N / gamma0CuspModulus N x.1) = true
  have hp (x : Gamma0CuspData N) : P x ↔ singularCusp χ (e x) := by
    change _ ↔ singularCusp χ ⟦((gamma0CuspRep N x.1.val (gamma0CuspDataLift N x)) : SL(2, ℤ) ⧸ Gamma0 N)⟧
    rw [singularCusp_mk_iff, singularAt_iff, (gamma0CuspRep_firstColumn _ _ _).2,
      columnGcd_divisor _ _ (Nat.dvd_of_mem_divisors x.1.property)]
    exact trivialOnReductionKernel_iff K (Nat.div_dvd_of_dvd (gamma0CuspModulus_dvd N x.1))
  have hsum : (Finset.univ.filter P).card = ∑ x, if P x then 1 else 0 := by
    simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) P Finset.univ).symm
  rw [← Nat.card_congr (e.subtypeEquiv hp), Nat.card_eq_fintype_card, Fintype.card_subtype, hsum,
    Fintype.sum_sigma]
  simp only [P]
  unfold cuspTerm
  rw [← Finset.sum_attach N.divisors]
  apply Finset.sum_congr rfl
  intro d _
  simp only [gamma0CuspModulus]
  split_ifs <;> simp_all

end WeightTwoCusps.CharacterDimension
