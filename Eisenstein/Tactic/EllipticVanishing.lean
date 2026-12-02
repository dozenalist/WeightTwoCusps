module

public import Eisenstein.Tactic.Valence
public import Dimension.Character.Arithmetic
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! # Character vanishing when the cusps exhaust the valence formula -/

@[expose] public noncomputable section

open scoped MatrixGroups ModularForm
open UpperHalfPlane CongruenceSubgroup TauCeti

namespace WeightTwoCusps.Eisenstein

/-- When the cusp contribution exhausts the valence formula, a nonzero cusp
form has no zero in the upper half-plane. -/
theorem nonzero_at_of_cusp_mass {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (Gamma1 N) k)
    (hf : (⇑f : ℍ → ℂ) ≠ 0) (p : ℍ)
    (h : (k : ℚ) * ((N : ℚ) ^ 2 * ∏ l ∈ N.primeFactors, (1 - 1 / (l : ℚ) ^ 2)) ≤
      12 * (gamma1CuspSum N : ℚ)) : f p ≠ 0 := by
  classical
  let Γ : Subgroup (GL (Fin 2) ℝ) := Gamma1 N
  let o : MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk'' p
  have hcard : Nat.card (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ) = (Gamma1 N).index := by
    rw [← Subgroup.index_eq_card, ← Subgroup.relIndex,
      MonoidHom.range_eq_map (Matrix.SpecialLinearGroup.mapGL ℝ), ← Subgroup.relIndex_comap,
      Subgroup.comap_map_eq_self_of_injective Matrix.SpecialLinearGroup.mapGL_injective,
      Subgroup.relIndex_top_right]
  have htotal := ModularForm.valence_formula_finiteIndex f hf
  rw [hcard, CongruenceIndex.index_Gamma1_eq_prime_product] at htotal
  have hsum := Finset.sum_le_sum (s := Finset.univ) (f := fun _ ↦ (1 : ℚ))
    (g := fun c ↦ (ModularForm.orderAtCuspTranslationOrbit f c : ℚ))
    (fun c _ ↦ by exact_mod_cast (show 1 ≤ ModularForm.orderAtCuspTranslationOrbit f c from
      order_pos_at_cusp f hf c))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, gamma1_translation_orbit_card] at hsum
  have hs := single_le_finsum o
    (ModularForm.hasFiniteSupport_weightedOrderOfVanishingOnSubgroupOrbit f)
    (ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_nonneg f)
  have ho : ModularForm.weightedOrderOfVanishingOnSubgroupOrbit f o ≤ 0 := by linarith
  have hc : (0 : ℚ) < cardStabilizerOnOrbit o := by
    exact_mod_cast Nat.pos_of_ne_zero (ModularForm.cardStabilizerOnOrbit_ne_zero o)
  rw [ModularForm.weightedOrderOfVanishingOnSubgroupOrbit_def, div_le_iff₀ hc, zero_mul,
    ModularForm.orderOfVanishingOnSubgroupOrbit_mk] at ho
  exact (TauCeti.orderOfVanishingAt_eq_zero_iff f.holo' hf).mp (by
    have ht : 0 ≤ (TauCeti.orderOfVanishingAt ⇑f p : ℚ) := by
      exact_mod_cast TauCeti.orderOfVanishingAt_nonneg (f := (⇑f : ℍ → ℂ)) f.holo' p
    exact_mod_cast (show (TauCeti.orderOfVanishingAt ⇑f p : ℚ) = 0 by linarith only [ht, ho]))

/-- At a fixed point the automorphy factor of an element of finite order
has order dividing that element's order. -/
private theorem denom_pow_fixed {g : SL(2, ℤ)} {p : ℍ} (hp : g • p = p)
    (n : ℕ) : denom (Matrix.SpecialLinearGroup.mapGL ℝ (g ^ n)) p =
      denom (Matrix.SpecialLinearGroup.mapGL ℝ g) p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, map_mul, denom_cocycle_σ]
    change σ (Matrix.SpecialLinearGroup.mapGL ℝ g) (denom _ ((g • p : ℍ) : ℂ)) * _ = _
    rw [hp, ih, pow_succ]
    simp [σ, Matrix.SpecialLinearGroup.det_mapGL]

private theorem finrank_zero_elliptic {N k : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ) (γ : Gamma0 N)
    (he : (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))).IsElliptic)
    (hpow : (γ : SL(2, ℤ)) ^ k = 1)
    (hχ : K.contains (Gamma0Map N γ) = false)
    (h : (k : ℚ) * ((N : ℚ) ^ 2 * ∏ l ∈ N.primeFactors, (1 - 1 / (l : ℚ) ^ 2)) ≤
      12 * (gamma1CuspSum N : ℚ)) : Module.finrank ℂ (cuspFormsWithCharacter k χ) = 0 := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))
  let p := fixedPt g he
  have hg : 0 < g.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, show g.det = 1 from
      Matrix.SpecialLinearGroup.det_mapGL .., Units.val_one]
    exact zero_lt_one
  have hp : (γ : SL(2, ℤ)) • p = p :=
    (gl_smul_eq_self_iff_eq_fixedPt hg he).mpr rfl
  have hd := denom_pow_fixed hp k
  rw [hpow, map_one, denom_one] at hd
  apply finrank_zero_iff_forall_zero.mpr
  intro f
  apply Subtype.ext
  apply DFunLike.coe_injective
  by_contra hf
  have hne := nonzero_at_of_cusp_mass f.val hf p (by exact_mod_cast h)
  have heq := congrFun ((mem_cuspFormsWithCharacter_iff.mp f.property) γ) p
  change (⇑f.val ∣[(k : ℤ)] (γ : SL(2, ℤ))) p = χ (Gamma0Map N γ) * f.val p at heq
  rw [_root_.ModularForm.SL_slash_apply, hp, zpow_neg, zpow_natCast,
    TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← hd, inv_one, mul_one] at heq
  have hval : χ (Gamma0Map N γ) = 1 := (mul_left_eq_self₀.mp heq.symm).resolve_right hne
  have hk := (K.mem_iff ((Gamma0Map N).toHomUnits γ)).mpr hval
  exact Bool.noConfusion (hχ.symm.trans hk)

private def gammaFive : Gamma0 5 :=
  ⟨⟨!![2, -1; 5, -2], by decide⟩, Gamma0_mem.mpr (by decide)⟩

private def gammaSeven : Gamma0 7 :=
  ⟨⟨!![2, -1; 7, -3], by decide⟩, Gamma0_mem.mpr (by decide)⟩

private theorem mapGL_elliptic (A : SL(2, ℤ))
    (h : (A 0 0 + A 1 1) ^ 2 - 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) < 0) :
    (Matrix.SpecialLinearGroup.mapGL ℝ A).IsElliptic := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ A : Matrix (Fin 2) (Fin 2) ℝ)).IsElliptic
  rw [Matrix.SpecialLinearGroup.mapGL_coe_matrix]
  change ((A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)).discr < 0
  rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.map_apply]
  exact_mod_cast h

/-- The order-four stabilizer with lower-right entry `-2` forces vanishing
in weight four at level five when this entry acts nontrivially. -/
theorem finrank_four_five {χ : DirichletCharacter ℂ 5} (K : CharacterKernel χ)
    (hχ : K.contains (-2) = false) :
    Module.finrank ℂ (cuspFormsWithCharacter 4 χ) = 0 := by
  apply finrank_zero_elliptic (k := 4) K gammaFive _ (by decide +kernel) _ (by decide +kernel)
  · exact mapGL_elliptic _ (by decide +kernel)
  · exact hχ

/-- The order-three stabilizer with lower-right entry `-3` forces vanishing
in weight three at level seven when this entry acts nontrivially. -/
theorem finrank_three_seven {χ : DirichletCharacter ℂ 7} (K : CharacterKernel χ)
    (hχ : K.contains (-3) = false) :
    Module.finrank ℂ (cuspFormsWithCharacter 3 χ) = 0 := by
  apply finrank_zero_elliptic (k := 3) K gammaSeven _ (by decide +kernel) _ (by decide +kernel)
  · exact mapGL_elliptic _ (by decide +kernel)
  · exact hχ

end WeightTwoCusps.Eisenstein
