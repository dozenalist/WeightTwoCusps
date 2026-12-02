module

public import Dimension.Character.WeightShift
public import Dimension.Character.Genus
public import TauCeti.NumberTheory.ModularForms.QExpansion.Order
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.Tactic

/-! # Division by the discriminant and Fourier coefficients at the cusps -/

@[expose] public section
noncomputable section
open scoped MatrixGroups ModularForm Manifold Topology
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane Filter

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} {k : ℤ}

private theorem delta_slash (γ : SL(2, ℤ)) :
    ModularForm.discriminant ∣[(12 : ℤ)] γ = ModularForm.discriminant :=
  CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩

private theorem slash_ratio (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f / ModularForm.discriminant) ∣[k] γ = (f ∣[k + 12] γ) / ModularForm.discriminant := by
  simpa only [add_sub_cancel_right, delta_slash] using
    ModularForm.div_slash_SL2 (k + 12) 12 γ f ModularForm.discriminant

/-- Division by the discriminant succeeds precisely when the divided function vanishes
at each cusp. Its holomorphy on the upper half-plane and its character are automatic. -/
theorem mem_range_mulDiscriminant_iff (f : cuspFormsWithCharacter (k + 12) χ) :
    f ∈ LinearMap.range (mulDiscriminant k χ) ↔ ∀ γ : SL(2, ℤ),
      IsZeroAtImInfty ((⇑f.val ∣[k + 12] γ) / ModularForm.discriminant) := by
  constructor
  · rintro ⟨g, rfl⟩ γ
    have he : ⇑(mulDiscriminant k χ g).val = ⇑g.val * ModularForm.discriminant := rfl
    rw [he, ModularForm.mul_slash_SL2, delta_slash]
    have hh : (⇑g.val ∣[k] γ) * ModularForm.discriminant / ModularForm.discriminant =
        (⇑g.val ∣[k] γ) := funext fun z ↦ mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero z)
    rw [hh]
    exact CuspFormClass.zero_at_infty_slash g.val γ
  · intro h
    let g : CuspForm (Gamma1 N) k :=
      { toFun := ⇑f.val / ModularForm.discriminant
        slash_action_eq' := by
          rintro _ ⟨γ, hγ, rfl⟩
          change (⇑f.val / ModularForm.discriminant) ∣[k] γ = _
          rw [slash_ratio, show (⇑f.val ∣[k + 12] γ) = ⇑f.val from
            f.val.slash_action_eq' _ ⟨γ, hγ, rfl⟩]
        holo' := f.val.holo'.div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero
        zero_at_cusps' {c} hc := by
          rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
          apply (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr
          intro γ _
          rw [slash_ratio]
          exact h γ }
    have hg : g ∈ cuspFormsWithCharacter k χ := by
      apply mem_cuspFormsWithCharacter_iff.mpr
      intro γ
      change (⇑f.val / ModularForm.discriminant) ∣[k] (γ : SL(2, ℤ)) = _
      have hf : (⇑f.val ∣[k + 12] (γ : SL(2, ℤ))) = χ (Gamma0Map N γ) • ⇑f.val :=
        (mem_cuspFormsWithCharacter_iff.mp f.property) γ
      rw [slash_ratio, hf]
      exact funext fun z ↦ mul_div_assoc _ _ _
    exact ⟨⟨g, hg⟩, Subtype.ext (CuspForm.ext fun z ↦
      div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z))⟩

omit [NeZero N] in
theorem gamma1_slash_periodic {A : Type*} [FunLike A ℍ ℂ]
    [SlashInvariantFormClass A (Gamma1 N) k] (f : A) (γ : SL(2, ℤ)) :
    Function.Periodic ((⇑f ∣[k] γ) ∘ ofComplex) (N : ℝ) := by
  let v : SlashInvariantForm (Gamma N) k :=
    { toFun := ⇑f ∣[k] γ
      slash_action_eq' := by
        rintro _ ⟨δ, hδ, rfl⟩
        change (⇑f ∣[k] γ) ∣[k] δ = ⇑f ∣[k] γ
        rw [← SlashAction.slash_mul]
        have heq : γ * δ = (γ * δ * γ⁻¹) * γ := by group
        rw [heq, SlashAction.slash_mul]
        have hi := (Gamma_normal N).conj_mem δ hδ γ
        rw [show (⇑f ∣[k] (γ * δ * γ⁻¹)) = ⇑f from
          SlashInvariantFormClass.slash_action_eq f _ ⟨_, Gamma_le_Gamma1 N hi, rfl⟩] }
  exact SlashInvariantFormClass.periodic_comp_ofComplex v (by simp [strictPeriods_Gamma])

omit [NeZero N] in
theorem slash_periodic (f : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    Function.Periodic ((⇑f ∣[k] γ) ∘ ofComplex) (N : ℝ) := gamma1_slash_periodic f γ

private theorem disc_periodic (N : ℕ) :
    Function.Periodic (ModularForm.discriminant ∘ ofComplex) (N : ℝ) := by
  have hp : Function.Periodic (ModularForm.discriminant ∘ ofComplex) (1 : ℝ) :=
    SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant one_mem_strictPeriods_SL
  simpa only [Complex.ofReal_one, Complex.ofReal_natCast, mul_one] using hp.nat_mul N

theorem discriminant_order_at_width (N : ℕ) [NeZero N] :
    (qExpansion (N : ℝ) ModularForm.discriminant).order = (N : ℕ∞) := by
  simpa [ModularForm.discriminant_qExpansion_order] using TauCeti.qExpansion_nat_mul_order
    (g := ModularForm.discriminant) one_pos (NeZero.pos N)
    (SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
      one_mem_strictPeriods_SL) (ModularFormClass.bdd_at_infty CuspForm.discriminant)
    CuspForm.discriminant.holo'

/-- If the numerator has at least one extra zero in the cusp coordinate, the
ratio tends to zero. This statement also applies when the numerator is identically zero. -/
theorem ratio_vanishes {w : ℝ} (hw : 0 < w) {a b : ℍ → ℂ} (n : ℕ)
    (pa : Function.Periodic (a ∘ ofComplex) w) (pb : Function.Periodic (b ∘ ofComplex) w)
    (ha : AnalyticAt ℂ (cuspFunction w a) 0) (hb : AnalyticAt ℂ (cuspFunction w b) 0)
    (oa : ((n + 1 : ℕ) : ℕ∞) ≤ (qExpansion w a).order)
    (ob : (qExpansion w b).order = (n : ℕ∞)) : IsZeroAtImInfty (a / b) := by
  rw [TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction ha] at oa
  rw [TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction hb] at ob
  obtain ⟨u, hu, hau⟩ := (natCast_le_analyticOrderAt ha).mp oa
  obtain ⟨v, hv, hv0, hbv⟩ := hb.analyticOrderAt_eq_natCast.mp ob
  let q := fun τ : ℍ ↦ Function.Periodic.qParam w τ
  have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty hw
  have ht : Tendsto (fun z : ℂ ↦ z * u z / v z) (𝓝 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun z : ℂ ↦ z * u z / v z) 0 := by
      fun_prop (disch := assumption)
    simpa only [zero_mul, zero_div] using hcont.tendsto
  apply (ht.comp hq).congr'
  filter_upwards [hq.eventually hau, hq.eventually hbv] with τ h₁ h₂
  change q τ * u (q τ) / v (q τ) = a τ / b τ
  have hq0 : q τ ≠ 0 := Function.Periodic.qParam_ne_zero _
  rw [← eq_cuspFunction τ hw.ne' pa, ← eq_cuspFunction τ hw.ne' pb, h₁, h₂]
  simp only [sub_zero, smul_eq_mul, pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero n hq0)]

theorem analyticAt_cuspFunction_slash (g : CuspForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (N : ℝ) (⇑g ∣[k] γ)) 0 :=
  analyticAt_cuspFunction_zero (Nat.cast_pos.mpr (NeZero.pos N)) (slash_periodic g γ)
    (g.holo'.slash k _) (ModularFormClass.bdd_at_infty_slash g γ)

/-- At principal width `N` the image of multiplication by `Δ` is the common kernel
of Fourier coefficients numbered zero through `N` at the translates of infinity. -/
theorem mem_range_mulDiscriminant_iff_coeff (f : cuspFormsWithCharacter (k + 12) χ) :
    f ∈ LinearMap.range (mulDiscriminant k χ) ↔ ∀ (γ : SL(2, ℤ)) (i : ℕ), i ≤ N →
      (qExpansion (N : ℝ) (⇑f.val ∣[k + 12] γ)).coeff i = 0 := by
  have hw : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hd := analyticAt_cuspFunction_zero hw (disc_periodic N) CuspForm.discriminant.holo'
    (ModularFormClass.bdd_at_infty CuspForm.discriminant)
  constructor
  · rintro ⟨g, rfl⟩ γ i hi
    have hg : 1 ≤ (qExpansion (N : ℝ) (⇑g.val ∣[k] γ)).order := by
      rw [PowerSeries.one_le_order_iff_constCoeff_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff,
        qExpansion_coeff_zero hw (analyticAt_cuspFunction_slash _ _) (slash_periodic _ _)]
      exact (CuspFormClass.zero_at_infty_slash g.val γ).valueAtInfty_eq_zero
    have he : ⇑(mulDiscriminant k χ g).val = ⇑g.val * ModularForm.discriminant := rfl
    rw [he, ModularForm.mul_slash_SL2, delta_slash, qExpansion_mul (analyticAt_cuspFunction_slash _ _) hd]
    apply PowerSeries.coeff_of_lt_order
    rw [PowerSeries.order_mul, discriminant_order_at_width]
    exact lt_of_lt_of_le (show (i : ℕ∞) < 1 + (N : ℕ∞) by exact_mod_cast (by omega : i < 1 + N))
      (add_le_add hg le_rfl)
  · intro h
    apply (mem_range_mulDiscriminant_iff f).mpr
    intro γ
    apply ratio_vanishes hw N (slash_periodic f.val γ) (disc_periodic N) (analyticAt_cuspFunction_slash _ _) hd
      _ (discriminant_order_at_width N)
    exact PowerSeries.nat_le_order_iff.mpr fun i hi ↦ h γ i (by omega)

theorem slash_eq_of_reduction_eq (f : CuspForm (Gamma1 N) k) {γ δ : SL(2, ℤ)}
    (he : reduction N γ = reduction N δ) : ⇑f ∣[k] γ = ⇑f ∣[k] δ := by
  have hm : γ * δ⁻¹ ∈ Gamma N := Gamma_mem'.mpr (by
    change reduction N (γ * δ⁻¹) = 1
    rw [map_mul, map_inv, he, mul_inv_cancel])
  calc ⇑f ∣[k] γ = ⇑f ∣[k] ((γ * δ⁻¹) * δ) := by rw [inv_mul_cancel_right]
       _ = ⇑f ∣[k] δ := by
         rw [SlashAction.slash_mul, show (⇑f ∣[k] (γ * δ⁻¹)) = ⇑f from
           f.slash_action_eq' _ ⟨_, Gamma_le_Gamma1 N hm, rfl⟩]

/-- Integral representatives for indexing the finitely many translated Fourier expansions. -/
def cuspJetLift (A : SL(2, ZMod N)) : SL(2, ℤ) :=
  Function.surjInv Matrix.SpecialLinearGroup.map_intCast_zmod_surjective A

theorem reduction_cuspJetLift (A : SL(2, ZMod N)) : reduction N (cuspJetLift A) = A :=
  Function.surjInv_eq _ _

/-- The finite tuple of Fourier coefficients of each translate through degree `N`. -/
def cuspJets (j : ℤ) (χ : DirichletCharacter ℂ N) :
    cuspFormsWithCharacter j χ →ₗ[ℂ] (SL(2, ZMod N) → Fin (N + 1) → ℂ) where
  toFun f A i := (qExpansion (N : ℝ) (⇑f.val ∣[j] (cuspJetLift A))).coeff i.val
  map_add' f g := by
    funext A i
    change (qExpansion _ ((⇑f.val + ⇑g.val) ∣[j] (cuspJetLift A))).coeff i.val = _
    rw [SlashAction.add_slash, qExpansion_add (analyticAt_cuspFunction_slash _ _)
      (analyticAt_cuspFunction_slash _ _), map_add]
    rfl
  map_smul' c f := by
    funext A i
    change (qExpansion _ ((c • ⇑f.val) ∣[j] (mapGL ℝ (cuspJetLift A)))).coeff i.val = _
    rw [ModularForm.smul_slash]
    rw [show σ (mapGL ℝ (cuspJetLift A)) c = c by simp]
    change (qExpansion _ (c • (⇑f.val ∣[j] cuspJetLift A))).coeff i.val = c • _
    rw [qExpansion_smul (analyticAt_cuspFunction_slash f.val (cuspJetLift A)) c, map_smul]

theorem ker_cuspJets (k : ℤ) (χ : DirichletCharacter ℂ N) :
    LinearMap.ker (cuspJets (k + 12) χ) = LinearMap.range (mulDiscriminant k χ) := by
  ext f
  rw [LinearMap.mem_ker, mem_range_mulDiscriminant_iff_coeff]
  constructor
  · intro h γ i hi
    have ht := congrFun (congrFun h (reduction N γ)) (⟨i, by omega⟩ : Fin (N + 1))
    change (qExpansion _ (⇑f.val ∣[k + 12] (cuspJetLift (reduction N γ)))).coeff i = 0 at ht
    rwa [slash_eq_of_reduction_eq f.val (reduction_cuspJetLift _)] at ht
  · intro h
    funext A i
    exact h _ _ (Nat.le_of_lt_succ i.isLt)

/-- The weight increment is the rank of a linear map to a finite list of cusp coefficients. -/
theorem finrank_discriminantQuotient_eq_jetRank (k : ℤ) (χ : DirichletCharacter ℂ N) :
    Module.finrank ℂ (discriminantQuotient k χ) =
      Module.finrank ℂ (LinearMap.range (cuspJets (k + 12) χ)) :=
  ((Submodule.quotEquivOfEq _ _ (ker_cuspJets k χ).symm).trans
    (cuspJets (k + 12) χ).quotKerEquivRange).finrank_eq

theorem finrank_eq_formula_iff_initial_and_jets (K : CharacterKernel χ) :
    (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ↔
      (∀ k : ℕ, 2 ≤ k → k < 14 →
        (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains) ∧
      (∀ k : ℕ, 2 ≤ k → (Module.finrank ℂ (LinearMap.range (cuspJets ((k : ℤ) + 12) χ)) : ℚ) =
        weightIncrement k K.contains) := by
  simpa only [finrank_discriminantQuotient_eq_jetRank] using finrank_eq_formula_iff_initial_and_quotient K

end WeightTwoCusps.CharacterDimension
