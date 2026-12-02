module

public import Eisenstein.TorsionWeightTwo
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Regularized weight-one torsion sums

Subtracting the constant and linear Taylor terms of the reciprocal gives an
absolutely convergent lattice sum. Its translation by a lattice vector adds
a period. Subtracting the corresponding period divided by the level makes
the result independent of the integral lift of the torsion point.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein

open _root_.EisensteinSeries UpperHalfPlane Matrix ModularForm Filter Set
open scoped MatrixGroups Topology Manifold

/-- The weight-one summand with its constant and linear Taylor terms removed. -/
def torsionWeightOneTerm (N : ℕ) (a x : Fin 2 → ℤ) (z : ℍ) : ℂ :=
  eisSummand 1 (N • x + a) z - eisSummand 1 (N • x) z +
    eisSummand (-1) a z * eisSummand 2 (N • x) z

/-- The absolutely convergent Taylor-regularized weight-one sum. -/
def torsionWeightOneR (N : ℕ) (a : Fin 2 → ℤ) (z : ℍ) : ℂ :=
  ∑' x, torsionWeightOneTerm N a x z

/-- The period-corrected sum of a torsion point. -/
def torsionWeightOne (N : ℕ) (a : Fin 2 → ℤ) (z : ℍ) : ℂ :=
  torsionWeightOneR N a z - (N : ℂ)⁻¹ * torsionWeightOneR N (N • a) z

private theorem norm_inv_remainder (u v : ℂ) :
    ‖u⁻¹-v⁻¹+(u-v)*v⁻¹^2‖ ≤ 2*‖u-v‖^2*(‖u⁻¹‖^3+‖v⁻¹‖^3) := by
  rcases eq_or_ne v 0 with rfl | hv
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    simp [norm_inv]
    field_simp
    norm_num
  rcases eq_or_ne u 0 with rfl | hu
  · have h : (0 : ℂ)⁻¹ - v⁻¹ + (0-v)*v⁻¹^2 = -2*v⁻¹ := by field_simp; ring
    rw [h]
    simp [norm_inv]
    field_simp
    norm_num
  have he : u⁻¹-v⁻¹+(u-v)*v⁻¹^2 = (u-v)^2*(u⁻¹*v⁻¹^2) := by field_simp; ring
  rw [he, norm_mul, norm_pow, norm_mul, norm_pow]
  rw [mul_comm 2, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rcases le_total ‖u⁻¹‖ ‖v⁻¹‖ with h | h
  · have h' : ‖u⁻¹‖*‖v⁻¹‖^2 ≤ ‖v⁻¹‖*‖v⁻¹‖^2 := by gcongr
    nlinarith [pow_nonneg (norm_nonneg u⁻¹) 3, pow_nonneg (norm_nonneg v⁻¹) 3]
  · have h' : ‖u⁻¹‖*‖v⁻¹‖^2 ≤ ‖u⁻¹‖*‖u⁻¹‖^2 := by gcongr
    nlinarith [pow_nonneg (norm_nonneg u⁻¹) 3, pow_nonneg (norm_nonneg v⁻¹) 3]

/-- The regularized weight-one term admits a cubic majorant, including at the zero lattice vector. -/
theorem torsionWeightOneTerm_bound (N : ℕ) (a x : Fin 2 → ℤ) (z : ℍ) :
    ‖torsionWeightOneTerm N a x z‖ ≤ 2 * ‖(a 0 : ℂ)*z+a 1‖^2 *
      (‖eisSummand 3 (N • x + a) z‖ + ‖eisSummand 3 (N • x) z‖) := by
  let y := N • x
  let u : ℂ := ((y+a) 0 : ℂ)*z+(y+a) 1
  let v : ℂ := (y 0 : ℂ)*z+y 1
  have hd : u-v = (a 0 : ℂ)*z+a 1 := by simp [u,v,add_mul]; ring
  have h := norm_inv_remainder u v
  rw [hd] at h
  simpa only [torsionWeightOneTerm, eisSummand, u, v, y, neg_neg,
    _root_.zpow_neg, zpow_ofNat, pow_one, ← inv_pow, norm_pow] using h

private theorem lattice_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun x : Fin 2 → ℤ ↦ N • x) := by
  intro x y h
  ext i
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr (NeZero.ne N)) (congrFun h i)

theorem summable_torsionWeightOneTerm {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    Summable (fun x ↦ torsionWeightOneTerm N a x z) := by
  have h := summable_norm_eisSummand (k := 3) (by decide) z
  have hi := lattice_injective N
  have hs := ((h.comp_injective ((add_left_injective a).comp hi)).add (h.comp_injective hi)).mul_left
    (2 * ‖(a 0 : ℂ)*z+a 1‖^2)
  exact hs.of_norm_bounded fun x ↦ torsionWeightOneTerm_bound N a x z

/-- The Taylor remainder admits horizontal summation by absolute convergence. -/
theorem torsionWeightOneR_eq_tsum_rows {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) (z : ℍ) :
    torsionWeightOneR N a z = ∑' c : ℤ, ∑' d : ℤ, torsionWeightOneTerm N a ![c,d] z := by
  let F (x : Fin 2 → ℤ) := torsionWeightOneTerm N a x z
  have hs := (finTwoArrowEquiv ℤ).symm.summable_iff.mpr (summable_torsionWeightOneTerm (N := N) a z)
  change (∑' x, F x) = _
  rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq F]
  exact hs.tsum_prod

private theorem linear_summand_add (a b : Fin 2 → ℤ) (z : ℍ) :
    eisSummand (-1) (a+b) z = eisSummand (-1) a z + eisSummand (-1) b z := by
  simp [eisSummand, add_mul]
  ring

/-- A change of integral origin adds exactly its period to the regularized sum. -/
theorem torsionWeightOneR_add_period {N : ℕ} [NeZero N] (a b : Fin 2 → ℤ) (z : ℍ) :
    torsionWeightOneR N (a+N • b) z = torsionWeightOneR N a z + torsionWeightOneR N (N • b) z := by
  let A := eisSummand (-1) a z
  let D (x : Fin 2 → ℤ) := eisSummand 2 (N • x+N • b) z - eisSummand 2 (N • x) z
  have he (x : Fin 2 → ℤ) : torsionWeightOneTerm N (a+N • b) x z =
      (torsionWeightOneTerm N a (x+b) z + torsionWeightOneTerm N (N • b) x z) - A * D x := by
    simp only [torsionWeightOneTerm, D, A, linear_summand_add, smul_add,
      show N • x + N • b + a = N • x + (a+N • b) by abel]
    ring
  have htr : Summable (fun x ↦ torsionWeightOneTerm N a (x+b) z) :=
    (summable_torsionWeightOneTerm (N := N) a z).comp_injective (add_left_injective b)
  have hper := summable_torsionWeightOneTerm (N := N) (N • b) z
  have herr : Summable D := summable_torsionWeightTwo (N := N) (N • b) z
  have ht : (∑' x, torsionWeightOneTerm N a (x+b) z) = torsionWeightOneR N a z :=
    (Equiv.addRight b).tsum_eq (fun x ↦ torsionWeightOneTerm N a x z)
  have hD : (∑' x, D x) = 0 := by
    have h := congrFun (torsionWeightTwo_add_period (N := N) 0 b) z
    simpa [torsionWeightTwo, D] using h
  rw [torsionWeightOneR, tsum_congr he,
    (htr.add hper).tsum_sub (herr.mul_left A),
    htr.tsum_add hper, ht, tsum_mul_left, hD, mul_zero, sub_zero]
  rfl

private theorem torsionWeightOneR_period_nsmul {N : ℕ} [NeZero N] (m : ℕ) (b : Fin 2 → ℤ) (z : ℍ) :
    torsionWeightOneR N (m • (N • b)) z = (m : ℂ) * torsionWeightOneR N (N • b) z := by
  induction m with
  | zero => simp [torsionWeightOneR, torsionWeightOneTerm, eisSummand]
  | succ m ih =>
    rw [succ_nsmul, torsionWeightOneR_add_period, ih, Nat.cast_succ]
    ring

theorem torsionWeightOne_add_period {N : ℕ} [NeZero N] (a b : Fin 2 → ℤ) :
    torsionWeightOne N (a+N • b) = torsionWeightOne N a := by
  funext z
  simp only [torsionWeightOne, smul_add, torsionWeightOneR_add_period, torsionWeightOneR_period_nsmul]
  field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)]
  ring

theorem torsionWeightOne_congr {N : ℕ} [NeZero N] {a b : Fin 2 → ℤ}
    (h : ∀ i, (a i : ZMod N) = (b i : ZMod N)) :
    torsionWeightOne N a = torsionWeightOne N b := by
  have hd (i : Fin 2) : (N : ℤ) ∣ a i-b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [h])
  choose c hc using hd
  have he : a = b + N • c := by
    ext i
    change a i = b i + ↑N * c i
    rw [← hc i]
    abel
  rw [he, torsionWeightOne_add_period]

private theorem torsionWeightOneTerm_SL2 (N : ℕ) (a x : Fin 2 → ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    torsionWeightOneTerm N a x (γ • z) =
      denom γ z * torsionWeightOneTerm N (a ᵥ* γ) (x ᵥ* γ) z := by
  simp only [torsionWeightOneTerm, eisSummand_SL2_apply, add_vecMul, smul_vecMul,
    _root_.zpow_neg, zpow_ofNat]
  field_simp [denom_ne_zero γ z]

private theorem torsionWeightOneR_SL2 (N : ℕ) (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    torsionWeightOneR N a (γ • z) = denom γ z * torsionWeightOneR N (a ᵥ* γ) z := by
  let e : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ) := Matrix.toLinearEquivRight'OfInv
    (M := ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) (M' := (γ : Matrix (Fin 2) (Fin 2) ℤ))
    (by simp [Matrix.adjugate_mul]) (by simp [Matrix.mul_adjugate])
  have he (x : Fin 2 → ℤ) : e x = x ᵥ* γ := rfl
  simp only [torsionWeightOneR, torsionWeightOneTerm_SL2, tsum_mul_left]
  apply congrArg (fun t : ℂ ↦ denom γ z * t)
  let F (x : Fin 2 → ℤ) := torsionWeightOneTerm N (a ᵥ* γ) x z
  have h : (∑' x, F (e x)) = ∑' x, F x := e.tsum_eq F
  simpa only [F, he] using h

/-- Integral slash covariance of the period-corrected torsion sum. -/
theorem torsionWeightOne_slash (N : ℕ) (a : Fin 2 → ℤ) (γ : SL(2, ℤ)) :
    torsionWeightOne N a ∣[(1 : ℤ)] γ = torsionWeightOne N (a ᵥ* γ) := by
  funext z
  rw [SL_slash_apply]
  simp only [torsionWeightOne, torsionWeightOneR_SL2, smul_vecMul, _root_.zpow_neg, zpow_one]
  field_simp [denom_ne_zero γ z]

/-- The period-corrected torsion sum on the principal congruence subgroup. -/
def torsionWeightOneSIF (N : ℕ) [NeZero N] (a : Fin 2 → ℤ) :
    SlashInvariantForm (CongruenceSubgroup.Gamma N) 1 where
  toFun := torsionWeightOne N a
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩
    change torsionWeightOne N a ∣[(1 : ℤ)]
      (SpecialLinearGroup.toGL (SpecialLinearGroup.map (Int.castRingHom ℝ) γ)) = _
    rw [← SL_slash, torsionWeightOne_slash]
    apply torsionWeightOne_congr
    intro i
    have h := congrFun (TauCeti.EisensteinSeries.intCast_comp_vecMul (N := N) a γ) i
    simpa [CongruenceSubgroup.Gamma_mem'.mp hγ] using h

/-- The weight-one remainder converges locally uniformly on the upper half-plane. -/
theorem torsionWeightOneR_tendstoLocallyUniformly {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    TendstoLocallyUniformly (fun s : Finset (Fin 2 → ℤ) ↦ fun z : ℍ ↦ ∑ x ∈ s, torsionWeightOneTerm N a x z)
      (torsionWeightOneR N a) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A, B, hB, hstrip⟩ := subset_verticalStrip_of_isCompact hK
  obtain ⟨bound, hC⟩ := hK.exists_bound_of_continuousOn
    (f := fun z : ℍ ↦ (a 0 : ℂ)*z + a 1) (by fun_prop)
  let U (x : Fin 2 → ℤ) := r ⟨⟨A,B⟩,hB⟩ ^ (-(3 : ℝ)) * ‖x‖ ^ (-(3 : ℝ))
  have hU : Summable U := (summable_one_div_norm_rpow (by norm_num : (2 : ℝ) < 3)).mul_left _
  have hu (x : Fin 2 → ℤ) (z : ℍ) (hz : z ∈ K) : ‖eisSummand 3 x z‖ ≤ U x := by
    simpa only [eisSummand, U, one_div, ← _root_.zpow_neg, norm_zpow, ← Real.rpow_intCast,
      Int.cast_neg, Int.cast_ofNat] using
      summand_bound_of_mem_verticalStrip (k := (3 : ℝ)) (by positivity) x hB (hstrip hz)
  have hi := lattice_injective N
  have hsum := ((hU.comp_injective ((add_left_injective a).comp hi)).add
    (hU.comp_injective hi)).mul_left (2 * bound^2)
  refine tendstoUniformlyOn_tsum (hu := hsum) (fun x z hz ↦ ?_)
  apply (torsionWeightOneTerm_bound N a x z).trans
  exact mul_le_mul (by gcongr; exact hC z hz) (add_le_add (hu _ z hz) (hu _ z hz))
    (by positivity) (by positivity)

/-- The absolutely convergent regularization is holomorphic in the modular variable. -/
theorem torsionWeightOneR_mdifferentiable {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    MDiff (torsionWeightOneR N a) := by
  intro τ
  suffices DifferentiableAt ℂ (↑ₕ(torsionWeightOneR N a)) τ.1 by
    convert! MDifferentiableAt.comp τ (DifferentiableAt.mdifferentiableAt this) τ.mdifferentiable_coe
    exact funext fun z ↦ (comp_ofComplex (torsionWeightOneR N a) z).symm
  refine DifferentiableOn.differentiableAt ?_ (isOpen_upperHalfPlaneSet.mem_nhds τ.2)
  have hloc : TendstoLocallyUniformlyOn (fun s : Finset (Fin 2 → ℤ) ↦
      ↑ₕ(fun z : ℍ ↦ ∑ x ∈ s, torsionWeightOneTerm N a x z))
      (↑ₕ(torsionWeightOneR N a)) atTop {z : ℂ | 0 < z.im} := by
    rw [← upperHalfPlaneSet, ← range_coe, ← image_univ]
    apply TendstoLocallyUniformlyOn.comp (s := ⊤) _ _ _ (OpenPartialHomeomorph.continuousOn_symm _)
    · simp only [Set.top_eq_univ, tendstoLocallyUniformlyOn_univ]
      exact torsionWeightOneR_tendstoLocallyUniformly a
    · simp only [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target, Set.top_eq_univ,
        mapsTo_range_iff, Set.mem_univ, forall_const]
  exact hloc.differentiableOn (Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum
    fun x _ ↦ ((eisSummand_extension_differentiableOn 1 _).sub (eisSummand_extension_differentiableOn 1 _)).add
      ((eisSummand_extension_differentiableOn (-1) a).mul (eisSummand_extension_differentiableOn 2 _)))
    isOpen_upperHalfPlaneSet

theorem torsionWeightOne_mdifferentiable {N : ℕ} [NeZero N] (a : Fin 2 → ℤ) :
    MDiff (torsionWeightOneSIF N a) :=
  (torsionWeightOneR_mdifferentiable a).sub (mdifferentiable_const.mul (torsionWeightOneR_mdifferentiable (N • a)))

end WeightTwoCusps.Eisenstein
