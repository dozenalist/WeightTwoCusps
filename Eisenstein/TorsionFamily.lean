module

public import Eisenstein.TorsionCharacter
public import TauCeti.Analysis.Complex.Periodic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.ConstantTerm
public import Mathlib.RingTheory.PowerSeries.Expand

/-! # Character descent and Fourier coefficients for a finite family of torsion forms -/

@[expose] public noncomputable section

open Filter Matrix Matrix.SpecialLinearGroup UpperHalfPlane CongruenceSubgroup ModularForm
open TauCeti.EisensteinSeries
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- A family whose weight-k slash action agrees with the right action on torsion labels. -/
structure TorsionFamily (N : ℕ) (k : ℤ) where
  form : (Fin 2 → ZMod N) → ModularForm (Gamma N) k
  slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    ⇑(form a) ∣[k] γ = ⇑(form (a ᵥ* (γ : SL(2, ZMod N))))

namespace TorsionFamily
variable (F : TorsionFamily N k)

def weighted (W : (Fin 2 → ZMod N) → ℂ) : ModularForm (Gamma N) k :=
  ∑ a, W a • F.form a

theorem weighted_coe (W : (Fin 2 → ZMod N) → ℂ) :
    ⇑(F.weighted W) = ∑ a, W a • ⇑(F.form a) := by
  simp only [weighted, FunLike.coe_sum, FunLike.coe_smul]

theorem weighted_slash (W : (Fin 2 → ZMod N) → ℂ) (γ : SL(2, ℤ)) :
    ⇑(F.weighted W) ∣[k] γ =
      ⇑(F.weighted (fun a ↦ W (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N))))) := by
  let A : SL(2, ZMod N) := γ
  let e := Matrix.toLinearEquivRight'OfInv
    (M := ((A⁻¹ : SL(2, ZMod N)) : Matrix (Fin 2) (Fin 2) (ZMod N))) (M' := A.val)
    (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have he (a : Fin 2 → ZMod N) : e a = a ᵥ* (γ : SL(2, ZMod N)) := rfl
  have he' (a : Fin 2 → ZMod N) : e.symm a = a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) := by
    change a ᵥ* (A⁻¹ : SL(2, ZMod N)).val = _
    rw [show ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N)) = A⁻¹ from map_inv _ _]
  simp only [weighted_coe, SlashAction.sum_slash, SL_smul_slash, F.slash, ← he, ← he']
  rw [← e.toEquiv.sum_comp (fun a ↦ W (e.symm a) • ⇑(F.form a))]
  simp

variable {u v : ℕ} (ψ : DirichletCharacter ℂ u) (φ : DirichletCharacter ℂ v) (huv : u*v ∣ N)

include huv in
theorem char_slash {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ⇑(F.weighted (charWeight N ψ φ)) ∣[k] γ =
      (ψ (γ 1 1 : ZMod u) * φ (γ 1 1 : ZMod v)) • ⇑(F.weighted (charWeight N ψ φ)) := by
  rw [weighted_slash]
  simp only [weighted_coe, Finset.smul_sum, smul_smul]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  have h := charWeight_vecMul_inv ψ φ huv hγ (liftTorsion a)
  rw [intCast_comp_vecMul, show (↑) ∘ liftTorsion a = a from
    funext (fun _ ↦ by simp [liftTorsion])] at h
  exact h

/-- The character-weighted sum with its prescribed nebentypus on Γ₁(N). -/
def characterForm : modFormCharSpace k
    (ψ.changeLevel (dvd_of_mul_right_dvd huv) * φ.changeLevel (dvd_of_mul_left_dvd huv)).toUnitHom := by
  let f := F.weighted (charWeight N ψ φ)
  have slash {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
      (f : ℍ → ℂ) ∣[k] mapGL ℝ g = (ψ (g 1 1 : ZMod u) * φ (g 1 1 : ZMod v)) • ⇑f :=
    (SL_slash (f : ℍ → ℂ) g).symm.trans (F.char_slash ψ φ huv hg)
  let g : ModularForm (Gamma1 N) k := ModularForm.ofSlashInvariant
    Subgroup.IsArithmetic.isCusp_of_isCusp f fun γ hγ ↦ by
      obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hγ
      obtain ⟨h0,h1⟩ := mem_Gamma1_iff.mp hA
      have hd {m : ℕ} (hm : m ∣ N) : ((A 1 1 : ℤ) : ZMod m) = 1 := by
        rw [← map_intCast (ZMod.castHom hm (ZMod m)), h1, map_one]
      rw [slash h0, hd (dvd_of_mul_right_dvd huv), hd (dvd_of_mul_left_dvd huv),
        map_one, map_one, one_mul, one_smul]
  refine ⟨g, ?_⟩
  rw [mem_modFormCharSpace_iff_nebentypus]
  intro A
  rw [show ⇑g = ⇑f by exact ModularForm.coe_ofSlashInvariant .., slash A.2,
    MulChar.coe_toUnitHom, MulChar.coeToFun_mul,
    Pi.mul_apply, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    DirichletCharacter.changeLevel_eq_cast_of_dvd]
  simp [Gamma0Map, ZMod.cast_intCast (dvd_of_mul_right_dvd huv),
    ZMod.cast_intCast (dvd_of_mul_left_dvd huv)]

theorem characterForm_coe : ((F.characterForm ψ φ huv).val : ℍ → ℂ) =
    ⇑(F.weighted (charWeight N ψ φ)) := ModularForm.coe_ofSlashInvariant ..

theorem characterForm_level_coeff (n : ℕ) :
    (qExpansion N (F.characterForm ψ φ huv).val).coeff n =
      ∑ a, charWeight N ψ φ a * (qExpansion N (F.form a)).coeff n := by
  have hp : (N : ℝ) ∈ ((Gamma N).map (mapGL ℝ)).strictPeriods := by
    simp [strictPeriods_Gamma]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [characterForm_coe, ← TauCeti.ModularForm.qExpansionLinearMap_apply hN hp]
  simp [weighted, map_sum, map_smul, smul_eq_mul]

/-- An integral slash permutes the torsion labels before taking their constant terms. -/
theorem characterForm_boundary (γ : SL(2, ℤ)) :
    constantTermAt γ (F.characterForm ψ φ huv).val =
      ∑ a, charWeight N ψ φ (a ᵥ* ((γ⁻¹ : SL(2, ℤ)) : SL(2, ZMod N))) *
        constantTermAt 1 (F.form a) := by
  have slashEq : (F.weighted (charWeight N ψ φ) : ℍ → ℂ) ∣[k] mapGL ℝ γ =
      _ := (SL_slash (F.weighted (charWeight N ψ φ) : ℍ → ℂ) γ).symm.trans
        (F.weighted_slash _ γ)
  apply tendsto_nhds_unique (tendsto_translate_constantTermAt γ _)
  rw [coe_translate, characterForm_coe, slashEq]
  change Tendsto (fun z ↦ (F.weighted _ : ModularForm _ _) z) _ _
  simp only [weighted_coe]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply tendsto_finsetSum
  intro a _
  have h := tendsto_translate_constantTermAt 1 (F.form a)
  rw [coe_translate, map_one, SlashAction.slash_one] at h
  exact h.const_mul _

end TorsionFamily

/-- Reading the coefficient at degree Nn with period N recovers degree n with period 1. -/
theorem qExpansion_period_level_coeff (f : ModularForm (Gamma1 N) k) (n : ℕ) :
    (qExpansion N f).coeff (N*n) = (qExpansion 1 f).coeff n := by
  let A := (qExpansion 1 f).expand N (NeZero.ne N)
  have hp := TauCeti.one_mem_strictPeriods_Gamma1_map N
  have hpN : (N : ℝ) ∈ ((Gamma1 N).map (mapGL ℝ)).strictPeriods := by
    simpa using ((Gamma1 N).map (mapGL ℝ)).strictPeriods.nsmul_mem hp N
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have key (z : ℍ) : HasSum (fun m ↦ A.coeff m • Function.Periodic.qParam N z ^ m) (f z) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (NeZero.ne N)) ?_).mp ?_
    · intro m hm
      have hd : ¬ N ∣ m := fun ⟨j,hj⟩ ↦ hm ⟨j,hj.symm⟩
      simp [A, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd]
    · apply (ModularForm.hasSum_qExpansion f one_pos hp z).congr_fun
      intro m
      have hq : Function.Periodic.qParam N z ^ N = Function.Periodic.qParam 1 z := by
        simpa using TauCeti.Periodic.qParam_nat_mul_pow (h := (1 : ℝ)) (NeZero.ne N) (z : ℂ)
      simp [A, Function.comp_apply, PowerSeries.coeff_expand_mul, pow_mul, hq]
  exact (ModularFormClass.qExpansion_coeff_unique hN hpN key (N*n)).symm.trans
    (PowerSeries.coeff_expand_mul ..)

end WeightTwoCusps.Eisenstein
