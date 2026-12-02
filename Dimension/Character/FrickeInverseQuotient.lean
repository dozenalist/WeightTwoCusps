module

public import Dimension.Character.CuspJets
public import Dimension.Character.LowerBoundQuotient
import Mathlib.Tactic

/-! # Recovering a character cusp form from a modular quotient -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm Manifold Topology
open UpperHalfPlane CongruenceSubgroup Filter Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

private theorem ratio_at_cusp_of_order_lt {u v : ℤ}
    (U : ModularForm (Gamma1 N) u) (V : ModularForm (Gamma1 N) v) (γ : SL(2, ℤ))
    (hlt : analyticOrderAt (cuspFunction (N : ℝ) (⇑V ∣[v] γ)) 0 <
      analyticOrderAt (cuspFunction (N : ℝ) (⇑U ∣[u] γ)) 0) :
    IsZeroAtImInfty ((⇑U ∣[u] γ) / (⇑V ∣[v] γ)) ∧
      ∀ᶠ τ : ℍ in atImInfty, (⇑V ∣[v] γ) τ ≠ 0 := by
  let b := ⇑V ∣[v] γ
  have hw : 0 < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have ha := analyticAt_cuspFunction_zero hw (gamma1_slash_periodic U γ)
    (U.holo'.slash u _) (ModularFormClass.bdd_at_infty_slash U γ)
  have hb := analyticAt_cuspFunction_zero hw (gamma1_slash_periodic V γ)
    (V.holo'.slash v _) (ModularFormClass.bdd_at_infty_slash V γ)
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  constructor
  · apply ratio_vanishes hw n (gamma1_slash_periodic U γ) (gamma1_slash_periodic V γ) ha hb
    · rw [TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction ha]
      rw [← hn] at hlt
      rcases eq_or_ne (analyticOrderAt (cuspFunction (N : ℝ) (⇑U ∣[u] γ)) 0) ⊤ with ht | ht
      · rw [ht]
        exact le_top
      · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp ht
        rw [← hm] at hlt ⊢
        exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hlt : n < m))
    · rw [TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction hb, hn]
  · obtain ⟨g, hg, hg0, he⟩ := hb.analyticOrderAt_eq_natCast.mp hn.symm
    let q := fun τ : ℍ ↦ Function.Periodic.qParam (N : ℝ) τ
    have hq : Tendsto q atImInfty (𝓝 0) := qParam_tendsto_atImInfty hw
    filter_upwards [hq.eventually he, hq.eventually (hg.continuousAt.eventually_ne hg0)]
      with τ hτ hnonzero
    rw [← eq_cuspFunction τ hw.ne' (gamma1_slash_periodic V γ), hτ]
    simp only [sub_zero, smul_eq_mul]
    exact mul_ne_zero (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _)) hnonzero

/-- Strict cusp orders and weak interior orders extend the fraction `A P / Q` to a cusp
form of the same character. The cross-multiplied identity holds at every zero of `Q`. -/
theorem exists_cuspFormWithCharacter_of_quotient_orders {k w : ℤ} {χ : DirichletCharacter ℂ N}
    (A : modFormCharSpace k χ.toUnitHom) (P Q : ModularForm (Gamma0 N) w) (hQ : Q ≠ 0)
    (hord : ∀ τ : ℍ, analyticOrderAt (⇑Q ∘ ofComplex) (τ : ℂ) ≤
      analyticOrderAt ((⇑A.val * ⇑P) ∘ ofComplex) (τ : ℂ))
    (hcusp : ∀ γ : SL(2, ℤ),
      analyticOrderAt (cuspFunction (N : ℝ) (⇑Q ∣[w] γ)) 0 <
        analyticOrderAt (cuspFunction (N : ℝ) ((⇑A.val * ⇑P) ∣[k + w] γ)) 0) :
    ∃ f : cuspFormsWithCharacter k χ, ∀ τ : ℍ, f.val τ * Q τ = A.val τ * P τ := by
  let U := A.val.mul (ModularForm.restrict (Gamma1_map_le_Gamma0_map N) P)
  let V := ModularForm.restrict (Gamma1_map_le_Gamma0_map N) Q
  have hV : V ≠ 0 := fun hz ↦ hQ (DFunLike.ext Q 0 fun τ ↦ congrFun
    (congrArg (fun f : ModularForm (Gamma1 N) w ↦ (f : ℍ → ℂ)) hz) τ)
  have hq γ := ratio_at_cusp_of_order_lt U V γ (hcusp γ)
  obtain ⟨f, h⟩ := exists_modForm_mul_eq_of_local_orders (Gamma1 N) k (add_comm w k)
    U V hV hord (fun γ ↦ by
      obtain ⟨C, hC⟩ := Asymptotics.IsBigO.bound (hq γ).1.isBoundedAtImInfty
      refine ⟨C, ?_⟩
      filter_upwards [hC, (hq γ).2] with τ hτ hne
      simp only [Pi.div_apply, norm_div, Pi.one_apply, norm_one, mul_one] at hτ
      exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mp hτ)
  have hprod : ⇑f * ⇑Q = ⇑A.val * ⇑P := funext h
  have hs (γ : SL(2, ℤ)) :
      (⇑f ∣[k] γ) * (⇑Q ∣[w] γ) = (⇑A.val * ⇑P) ∣[k + w] γ := by
    rw [← ModularForm.mul_slash_SL2, hprod]
  have hzero (γ : SL(2, ℤ)) : IsZeroAtImInfty (⇑f ∣[k] γ) := by
    apply (hq γ).1.congr'
    filter_upwards [(hq γ).2] with τ hne
    change ((⇑A.val * ⇑P) ∣[k + w] γ) τ / (⇑Q ∣[w] γ) τ = _
    change (⇑Q ∣[w] γ) τ ≠ 0 at hne
    rw [← hs, Pi.mul_apply, mul_div_cancel_right₀ _ hne]
  let F : CuspForm (Gamma1 N) k :=
    { f with
      zero_at_cusps' {c} hc := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        exact (OnePoint.isZeroAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ hzero γ }
  refine ⟨⟨F, mem_cuspFormsWithCharacter_iff.mpr fun γ ↦ ?_⟩, h⟩
  let c := χ (Gamma0Map N γ)
  change (⇑f ∣[k] (γ : SL(2, ℤ))) = c • ⇑f
  have hA : (⇑A.val ∣[k] (γ : SL(2, ℤ))) = c • ⇑A.val :=
    (mem_modFormCharSpace_iff_nebentypus _ _ _).mp A.property γ
  have hq0 : (⇑Q : ℍ → ℂ) ≠ 0 := fun hz ↦ hQ (DFunLike.coe_injective hz)
  have hγ := hs (γ : SL(2, ℤ))
  have hQγ : ⇑Q ∣[w] (γ : SL(2, ℤ)) = ⇑Q := Q.slash_action_eq' _ ⟨γ, γ.property, rfl⟩
  have hPγ : ⇑P ∣[w] (γ : SL(2, ℤ)) = ⇑P := P.slash_action_eq' _ ⟨γ, γ.property, rfl⟩
  rw [hQγ, ModularForm.mul_slash_SL2, hPγ, hA] at hγ
  have hcprod : ((⇑f ∣[k] (γ : SL(2, ℤ))) - c • ⇑f) * ⇑Q = 0 := by
    rw [sub_mul, hγ]
    ext τ
    change (c * A.val τ) * P τ - (c * f τ) * Q τ = 0
    have hτ : f τ * Q τ = A.val τ * P τ := h τ
    rw [mul_assoc, mul_assoc, hτ, sub_self]
  apply sub_eq_zero.mp
  exact ((UpperHalfPlane.mul_eq_zero_iff
    ((f.holo'.slash k _).sub (f.holo'.const_smul c)) Q.holo').mp hcprod).resolve_right hq0

end WeightTwoCusps.CharacterDimension
