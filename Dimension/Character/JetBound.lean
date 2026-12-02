module

public import Dimension.Character.CuspJets
public import Dimension.Gamma_0.Index
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import Mathlib.Tactic

/-! # A sharp index upper bound on the rank of the cusp coefficient conditions -/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm Manifold
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}

def jetRoot (N : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / N)

/-- A Fourier coefficient viewed as a function of the integral cusp representative. -/
def coefficientRow (f : CuspForm (Gamma1 N) k) (i : ℕ) (γ : SL(2, ℤ)) : ℂ :=
  (qExpansion (N : ℝ) (⇑f ∣[k] γ)).coeff i

theorem coefficientRow_translate (f : CuspForm (Gamma1 N) k) (i : ℕ) (γ : SL(2, ℤ)) :
    coefficientRow f i (γ * ModularGroup.T) = jetRoot N ^ i * coefficientRow f i γ := by
  have hw : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique hw
    (analyticAt_cuspFunction_slash f (γ * ModularGroup.T))
    (c := fun m ↦ jetRoot N ^ m * coefficientRow f m γ) (fun τ ↦ ?_) i
  have hT : ((⇑f ∣[k] γ) ∣[k] ModularGroup.T) τ = (⇑f ∣[k] γ) ((1 : ℝ) +ᵥ τ) := by
    simpa using TauCeti.ModularForm.slash_T_zpow_apply k 1 (⇑f ∣[k] γ) τ
  have hq : Function.Periodic.qParam (N : ℝ) (((1 : ℝ) +ᵥ τ : ℍ) : ℂ) =
      Function.Periodic.qParam (N : ℝ) τ * jetRoot N := by
    rw [UpperHalfPlane.coe_vadd]
    change Function.Periodic.qParam _ ((1 : ℂ) + (τ : ℂ)) = _
    rw [show 1 + (τ : ℂ) = (τ : ℂ) - (-1) by ring, TauCeti.Periodic.qParam_sub]
    simp [jetRoot]
  have h := UpperHalfPlane.hasSum_qExpansion hw (slash_periodic f γ) (f.holo'.slash k _)
    (ModularFormClass.bdd_at_infty_slash f γ) ((1 : ℝ) +ᵥ τ)
  rw [SlashAction.slash_mul, hT]
  convert h using 1
  funext m
  simp only [coefficientRow, hq, mul_pow, smul_eq_mul]
  ring

theorem coefficientRow_left (f : cuspFormsWithCharacter k χ) (i : ℕ) (δ : Gamma0 N)
    (γ : SL(2, ℤ)) :
    coefficientRow f.val i ((δ : SL(2, ℤ)) * γ) =
      χ (Gamma0Map N δ) * coefficientRow f.val i γ := by
  have hf : (⇑f.val ∣[k] (δ : SL(2, ℤ))) = χ (Gamma0Map N δ) • ⇑f.val :=
    (mem_cuspFormsWithCharacter_iff.mp f.property) δ
  have hsm : ((χ (Gamma0Map N δ) • ⇑f.val) ∣[k] γ) = χ (Gamma0Map N δ) • (⇑f.val ∣[k] γ) := by
    change ((χ (Gamma0Map N δ) • ⇑f.val) ∣[k] mapGL ℝ γ) = χ (Gamma0Map N δ) • (⇑f.val ∣[k] mapGL ℝ γ)
    rw [ModularForm.smul_slash]
    simp
  rw [coefficientRow, SlashAction.slash_mul, hf, hsm, qExpansion_smul (analyticAt_cuspFunction_slash _ _)]
  rfl

abbrev gamma0RightCosets (N : ℕ) := Quotient (QuotientGroup.rightRel (Gamma0 N))

/-- One complex number per right coset. Translation separates the first `N` positive
Fourier modes, so their sum on all coset representatives detects all of the jets. -/
def cosetJets (j : ℤ) (χ : DirichletCharacter ℂ N) :
    cuspFormsWithCharacter j χ →ₗ[ℂ] (gamma0RightCosets N → ℂ) where
  toFun f q := ∑ i : Fin N, cuspJets j χ f (reduction N q.out) i.succ
  map_add' f g := by funext q; simp [Finset.sum_add_distrib]
  map_smul' a f := by funext q; simp [Finset.mul_sum]

theorem cosetJets_apply (f : cuspFormsWithCharacter k χ) (q : gamma0RightCosets N) :
    cosetJets k χ f q = ∑ i : Fin N, coefficientRow f.val (i.val + 1) q.out := by
  change (∑ i : Fin N, (qExpansion _ (⇑f.val ∣[k] cuspJetLift (reduction N q.out))).coeff i.succ.val) = _
  rw [slash_eq_of_reduction_eq f.val (reduction_cuspJetLift _)]
  rfl

private theorem sum_rows_eq_zero (f : cuspFormsWithCharacter k χ) (hf : cosetJets k χ f = 0)
    (γ : SL(2, ℤ)) : ∑ i : Fin N, coefficientRow f.val (i.val + 1) γ = 0 := by
  let q : gamma0RightCosets N := Quotient.mk _ γ
  have hδ : γ * q.out⁻¹ ∈ Gamma0 N := (QuotientGroup.rightRel_apply).mp (Quotient.exact (Quotient.out_eq q))
  let δ : Gamma0 N := ⟨_, hδ⟩
  have he : (δ : SL(2, ℤ)) * q.out = γ := inv_mul_cancel_right _ _
  have hq : (∑ i : Fin N, coefficientRow f.val (i.val + 1) q.out) = 0 := by
    rw [← cosetJets_apply]
    exact congrFun hf q
  rw [← he]
  simp only [coefficientRow_left, ← Finset.mul_sum, hq, mul_zero]

private theorem rows_zero_of_cosetJets_eq_zero (f : cuspFormsWithCharacter k χ)
    (hf : cosetJets k χ f = 0) (i : Fin N) : coefficientRow f.val (i.val + 1) = 0 := by
  let T : Module.End ℂ (SL(2, ℤ) → ℂ) :=
    { toFun := fun v γ ↦ v (γ * ModularGroup.T)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let μ (i : Fin N) := jetRoot N ^ (i.val + 1)
  let v (i : Fin N) := coefficientRow f.val (i.val + 1)
  have hζ : IsPrimitiveRoot (jetRoot N) N := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hμ : Function.Injective μ := by
    intro a b h
    apply Fin.ext
    apply hζ.pow_inj a.isLt b.isLt
    exact mul_right_cancel₀ (show jetRoot N ≠ 0 from Complex.exp_ne_zero _)
      (by simpa only [μ, pow_succ] using h)
  have hind := T.eigenspaces_iSupIndep.comp hμ
  apply (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp hind Finset.univ v _ _ i (Finset.mem_univ i)
  · intro a _
    exact Module.End.mem_eigenspace_iff.mpr (funext fun γ ↦ coefficientRow_translate f.val _ γ)
  · exact funext fun γ ↦ by simpa [v, Finset.sum_apply] using sum_rows_eq_zero f hf γ

theorem ker_cosetJets (k : ℤ) (χ : DirichletCharacter ℂ N) :
    LinearMap.ker (cosetJets (k + 12) χ) = LinearMap.range (mulDiscriminant k χ) := by
  ext f
  rw [LinearMap.mem_ker, mem_range_mulDiscriminant_iff_coeff]
  constructor
  · intro h γ i hi
    cases i with
    | zero =>
      rw [qExpansion_coeff_zero (Nat.cast_pos.mpr (NeZero.pos N)) (analyticAt_cuspFunction_slash _ _)
        (slash_periodic _ _)]
      exact (CuspFormClass.zero_at_infty_slash f.val γ).valueAtInfty_eq_zero
    | succ m => exact congrFun (rows_zero_of_cosetJets_eq_zero f h ⟨m, by omega⟩) γ
  · intro h
    funext q
    rw [cosetJets_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h _ _ i.isLt

theorem finrank_discriminantQuotient_le_index (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (discriminantQuotient k χ) ≤ (Gamma0 N).index := by
  classical
  let e := (Submodule.quotEquivOfEq _ _ (ker_cosetJets k χ).symm).trans
    (cosetJets (k + 12) χ).quotKerEquivRange
  let q := QuotientGroup.quotientRightRelEquivQuotientLeftRel (Gamma0 N)
  letI : Fintype (SL(2, ℤ) ⧸ Gamma0 N) := Fintype.ofFinite _
  letI : Fintype (gamma0RightCosets N) := Fintype.ofEquiv _ q.symm
  calc Module.finrank ℂ (discriminantQuotient k χ) = _ := e.finrank_eq
       _ ≤ Module.finrank ℂ (gamma0RightCosets N → ℂ) := Submodule.finrank_le _
       _ = (Gamma0 N).index := by
         rw [Module.finrank_pi, ← Nat.card_eq_fintype_card]
         exact Nat.card_congr q

theorem finrank_discriminantQuotient_le_indexTerm (k : ℤ) (χ : DirichletCharacter ℂ N) :
    (Module.finrank ℂ (discriminantQuotient k χ) : ℚ) ≤ indexTerm N := by
  rw [show indexTerm N = ((Gamma0 N).index : ℚ) from (CongruenceIndex.Gamma0_index' N).symm]
  exact_mod_cast finrank_discriminantQuotient_le_index k χ

end WeightTwoCusps.CharacterDimension
