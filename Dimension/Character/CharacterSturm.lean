module

public import Dimension.Character.EisensteinBoundary
public import Dimension.Character.WeightTwoFormula
import Mathlib.Tactic

/-! # The character Sturm bound

Raising a character form to the order of the diamond group produces a form on
`Γ₀(N)`. Comparing orders of Fourier series gives the usual Sturm bound with
index `[SL₂(ℤ) : Γ₀(N)]` for each character individually (Stein, *Modular Forms,
a Computational Approach*, §9.4).
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

theorem slash_pow (g : SL(2, ℤ)) (k : ℤ) (f : ℍ → ℂ) (n : ℕ) :
    (f ^ n) ∣[(n : ℤ) * k] g = (f ∣[k] g) ^ n := by
  funext z
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply, mul_pow]
  rw [show -((n : ℤ) * k) = -k * (n : ℤ) by ring, zpow_mul, zpow_natCast]

/-- Raising to the order of the diamond group kills the character. -/
def powerToGamma0 {k : ℤ} (f : modFormCharSpace k χ.toUnitHom) :
    ModularForm (Gamma0 N) ((Fintype.card (ZMod N)ˣ : ℤ) * k) :=
    ModularForm.ofSlashInvariant Subgroup.IsArithmetic.isCusp_of_isCusp
      (f.val.pow (Fintype.card (ZMod N)ˣ)) (by
      rintro _ ⟨g, hg, rfl⟩
      let n := Fintype.card (ZMod N)ˣ
      let d : Gamma0 N := ⟨g, hg⟩
      let u := (Gamma0Map N).toHomUnits d
      let a : ℂ := χ.toUnitHom u
      have ha : a ^ n = 1 := by
        change ((χ.toUnitHom u ^ n : ℂˣ) : ℂ) = 1
        rw [← map_pow, pow_card_eq_one, map_one, Units.val_one]
      have hsl : ⇑f.val ∣[k] g = a • ⇑f.val :=
        (mem_modFormCharSpace_iff_nebentypus _ _ _).mp f.property d
      rw [ModularForm.coe_pow]
      change (⇑f.val ^ n) ∣[(n : ℤ) * k] g = ⇑f.val ^ n
      rw [slash_pow, hsl]
      funext z
      change (a * f.val z) ^ n = f.val z ^ n
      rw [mul_pow, ha, one_mul])

theorem coe_powerToGamma0 {k : ℤ} (f : modFormCharSpace k χ.toUnitHom) :
    ⇑(powerToGamma0 f) = ⇑f.val ^ Fintype.card (ZMod N)ˣ := by
  rw [powerToGamma0, ModularForm.coe_ofSlashInvariant, ModularForm.coe_pow]

/-- A modular form with character is zero as soon as its initial coefficients
through the Sturm bound for `Γ₀(N)` vanish. -/
theorem eq_zero_of_character_sturm {k : ℕ} (f : modFormCharSpace (k : ℤ) χ.toUnitHom)
    (hv : ∀ i ≤ k * (Gamma0 N).index / 12, (qExpansion 1 f.val).coeff i = 0) : f = 0 := by
  classical
  let n := Fintype.card (ZMod N)ˣ
  have hn : 0 < n := Fintype.card_pos
  let F := powerToGamma0 f
  have hcoe : ⇑F = ⇑(f.val.pow n) := by
    simp only [F, coe_powerToGamma0, ModularForm.coe_pow, n]
  have hq : qExpansion 1 F = (qExpansion 1 f.val) ^ n := by
    rw [hcoe, ModularForm.qExpansion_pow one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)]
  let t := k * (Gamma0 N).index
  have horder : ((t / 12 + 1 : ℕ) : ℕ∞) ≤ (qExpansion 1 f.val).order :=
    PowerSeries.nat_le_order _ _ fun i hi ↦ hv i (by omega)
  have hbound : n * t / 12 < n * (t / 12 + 1) := by
    apply Nat.div_lt_of_lt_mul
    calc
      n * t < n * (12 * (t / 12 + 1)) := Nat.mul_lt_mul_of_pos_left (by omega) hn
      _ = 12 * (n * (t / 12 + 1)) := by ring
  have hz : F = 0 := by
    apply TauCeti.ModularForm.sturm_bound_finiteIndex_SL2Z
    rw [strictWidthInfty_Gamma0, hq, PowerSeries.order_pow, nsmul_eq_mul]
    have h' : ((n * t / 12 : ℕ) : ℕ∞) < n * (qExpansion 1 f.val).order :=
      (show ((n * t / 12 : ℕ) : ℕ∞) < n * ((t / 12 + 1 : ℕ) : ℕ∞) by exact_mod_cast hbound).trans_le
        (by gcongr)
    rw [show (n : ℤ) * k * (Gamma0 N).index = ((n * t : ℕ) : ℤ) by
      dsimp [t]; ring, Int.toNat_natCast]
    exact h'
  apply Subtype.ext
  apply ModularForm.ext
  intro z
  have hz' := congrFun (hcoe.symm.trans (congrArg DFunLike.coe hz)) z
  change f.val z = 0
  simpa only [ModularForm.coe_pow, Pi.pow_apply, FunLike.coe_zero, Pi.zero_apply,
    pow_eq_zero_iff hn.ne'] using hz'

/-- The full modular-form character space is detected by the Sturm coefficient rows. -/
theorem finrank_modFormCharSpace_le_sturm (k : ℕ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (modFormCharSpace (k : ℤ) χ.toUnitHom) ≤ k * (Gamma0 N).index / 12 + 1 := by
  let b := k * (Gamma0 N).index / 12 + 1
  let Q := TauCeti.ModularForm.qExpansionLinearMap one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map N) (k : ℤ)
  let q := Q.comp (modFormCharSpace k χ.toUnitHom).subtype
  let a : modFormCharSpace k χ.toUnitHom →ₗ[ℂ] (Fin b → ℂ) :=
    LinearMap.pi fun i ↦ (PowerSeries.coeff i.val).comp q
  have hi : Function.Injective a := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply eq_zero_of_character_sturm f
    intro i hi
    simpa only [a, LinearMap.pi_apply, LinearMap.comp_apply, q, Q, Submodule.subtype_apply,
      TauCeti.ModularForm.qExpansionLinearMap_apply, Pi.zero_apply] using
      congrFun hf ⟨i, Nat.lt_succ_of_le hi⟩
  simpa [Module.finrank_pi, b] using LinearMap.finrank_le_finrank_of_injective hi

/-- Removing the independent constant terms sharpens the dimension bound for cusp forms. -/
theorem finrank_cusp_add_cuspTerm_le_sturm (k : ℕ) (K : CharacterKernel χ) (hk : 3 ≤ k)
    (hp : χ (-1) = (-1 : ℂ) ^ k) :
    Module.finrank ℂ (cuspFormsWithCharacter k χ) + cuspTerm K.contains ≤
      k * (Gamma0 N).index / 12 + 1 := by
  rw [← finrank_modFormCharSpace_eq_cusp_add (k := (k : ℤ)) K (by exact_mod_cast hk)
    (by simpa using hp)]
  exact finrank_modFormCharSpace_le_sturm k χ

end WeightTwoCusps.CharacterDimension
