module

public import Dimension.Character.RiemannRoch
public import Dimension.Character.EisensteinBoundary
public import Dimension.Character.FrickeField
public import Dimension.Character.FrickeOrder
public import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.Analysis.Meromorphic.Order
public import Dimension.Character.Specializations
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_degree_canonicalDivisor_eq_of_riemannRoch
public import Dimension.FLT.P2M.Sol.S_AlgebraicCurve_ell_eq_zero_of_degree_neg
import Mathlib.Tactic

/-! # Nonspeciality of the higher-weight character divisor

In weights at least three, the expected degree exceeds the canonical degree on
the modular curve X₀(N). This is the nonspecial-divisor step in
the Riemann–Roch proof (Diamond and Shurman, §§3.5–3.6). The elliptic sums are
bounded termwise by the ordinary elliptic counts, and the conductor condition
can only decrease the number of contributing cusps.
-/

@[expose] public noncomputable section

open AlgebraicCurve KaehlerDifferential
namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

private theorem ellipticTwo_lower (k : ℕ) (c : ZMod N → Bool) :
    -(ellipticTwo (CharacterKernel.trivial N).contains) / 4 ≤ gammaFour k * ellipticTwo c := by
  unfold ellipticTwo
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [CharacterKernel.trivial, ite_true]
  unfold gammaFour
  split_ifs <;> norm_num

private theorem ellipticThree_lower (k : ℕ) (c : ZMod N → Bool) :
    -(ellipticThree (CharacterKernel.trivial N).contains) / 3 ≤ gammaThree k * ellipticThree c := by
  unfold ellipticThree
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  simp only [CharacterKernel.trivial, ite_true]
  unfold gammaThree
  split_ifs <;> norm_num

private theorem cuspTerm_le_principal (c : ZMod N → Bool) :
    cuspTerm c ≤ cuspTerm (CharacterKernel.trivial N).contains := by
  unfold cuspTerm
  apply Finset.sum_le_sum
  intro d _
  simp [CharacterKernel.trivial, trivialOnReductionKernel]
  split <;> omega

/-- The Euler term at higher weight strictly exceeds the genus minus one. -/
theorem genus_sub_one_lt_eulerTerm (k : ℕ) (hk : 3 ≤ k) (c : ZMod N → Bool) :
    gamma0Dimension N - 1 < eulerTerm k c := by
  rw [← formula_weightTwo_trivial, formula]
  simp only [CharacterKernel.trivial, trivialOnReductionKernel, forall_const, implies_true,
    decide_true, and_self, ite_true, Nat.cast_ofNat]
  norm_num [gammaFour, gammaThree]
  have h₂ := ellipticTwo_lower k c
  have h₃ := ellipticThree_lower k c
  have hc : (cuspTerm c : ℚ) ≤ cuspTerm (CharacterKernel.trivial N).contains := by
    exact_mod_cast cuspTerm_le_principal c
  have hp : 0 < indexTerm N := by
    exact mul_pos (by exact_mod_cast NeZero.pos N) (Finset.prod_pos fun p _ ↦ by positivity)
  have hk' : (2 : ℚ) < k := by exact_mod_cast (by omega : 2 < k)
  have hpos := mul_pos (sub_pos.mpr hk') hp
  simp only [CharacterKernel.trivial] at h₂ h₃ hc
  unfold eulerTerm
  linarith only [hpos, h₂, h₃, hc]

section Trivialization

open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane Matrix.SpecialLinearGroup
variable {k : ℤ} {χ : DirichletCharacter ℂ N}

/-- A reference form of the same weight and character cancels the automorphy factor. -/
def formRatio (A : modFormCharSpace k χ.toUnitHom) :
    modFormCharSpace k χ.toUnitHom →ₗ[ℂ] (ℍ → ℂ) where
  toFun f := ⇑f.val / ⇑A.val
  map_add' f g := funext fun z ↦ add_div (f.val z) (g.val z) (A.val z)
  map_smul' a f := funext fun z ↦ mul_div_assoc a (f.val z) (A.val z)

omit [NeZero N] in
theorem formRatio_injective {A : modFormCharSpace k χ.toUnitHom} (hA : A ≠ 0) :
    Function.Injective (formRatio A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have hm : ⇑f.val * ⇑A.val = (0 : ℍ → ℂ) := by
    funext z
    have hz : f.val z / A.val z = 0 := congrFun hf z
    exact (div_eq_zero_iff.mp hz).elim (fun h ↦ mul_eq_zero_of_left h _)
      (fun h ↦ mul_eq_zero_of_right _ h)
  have hn : ⇑A.val ≠ (0 : ℍ → ℂ) := fun h ↦ hA (Subtype.ext (DFunLike.coe_injective h))
  exact Subtype.ext (DFunLike.coe_injective
    (((UpperHalfPlane.mul_eq_zero_iff f.val.holo' A.val.holo').mp hm).resolve_right hn))

omit [NeZero N] in
theorem formRatio_invariant (A f : modFormCharSpace k χ.toUnitHom) (g : Gamma0 N) :
    formRatio A f ∣[(0 : ℤ)] (g : SL(2, ℤ)) = formRatio A f := by
  have hs (b : modFormCharSpace k χ.toUnitHom) :
      ⇑b.val ∣[k] (g : SL(2, ℤ)) = (cuspCharacter χ g : ℂ) • ⇑b.val :=
    (mem_modFormCharSpace_iff_nebentypus _ _ _).mp b.property g
  have h := ModularForm.div_slash_SL2 k k (g : SL(2, ℤ)) ⇑f.val ⇑A.val
  rw [sub_self, hs, hs] at h
  change (⇑f.val / ⇑A.val) ∣[(0 : ℤ)] _ = _
  rw [h]
  ext z
  exact mul_div_mul_left _ _ (cuspCharacter χ g).ne_zero

omit [NeZero N] in
/-- The order of the invariant meromorphic function at an interior lift is the
difference of the two form orders, including at a zero of the reference form. -/
theorem formRatio_order (A f : modFormCharSpace k χ.toUnitHom) (τ : ℍ) :
    meromorphicOrderAt (formRatio A f ∘ ofComplex) (τ : ℂ) =
      meromorphicOrderAt (⇑f.val ∘ ofComplex) (τ : ℂ) -
        meromorphicOrderAt (⇑A.val ∘ ofComplex) (τ : ℂ) :=
  meromorphicOrderAt_div
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex f.val.holo' τ.im_pos).meromorphicAt
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex A.val.holo' τ.im_pos).meromorphicAt

omit [NeZero N] in
open scoped Pointwise Topology in
/-- In a cusp coordinate, division subtracts the orders of the translated
forms. This remains valid when the reference section vanishes at the cusp. -/
theorem formRatio_atCusp (A f : modFormCharSpace k χ.toUnitHom) (γ : SL(2, ℤ))
    {w : ℝ} (hw : 0 < w)
    (hΓ : w ∈ (ConjAct.toConjAct (mapGL ℝ γ)⁻¹ • (Gamma1 N).map (mapGL ℝ)).strictPeriods) :
    let q := cuspFunction w (formRatio A f ∣[(0 : ℤ)] γ)
    MeromorphicAt q 0 ∧ meromorphicOrderAt q 0 =
      meromorphicOrderAt (cuspFunction w (⇑f.val ∣[k] γ)) 0 -
        meromorphicOrderAt (cuspFunction w (⇑A.val ∣[k] γ)) 0 := by
  have ha (b : modFormCharSpace k χ.toUnitHom) :
      AnalyticAt ℂ (cuspFunction w (⇑b.val ∣[k] γ)) 0 := by
    have hs : ⇑b.val ∣[k] γ = ⇑(ModularForm.translate b.val (mapGL ℝ γ)) := by
      change (⇑b.val ∣[k] (γ : GL (Fin 2) ℝ)) = _
      rw [TauCeti.Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ModularForm.coe_translate]
    rw [hs]
    exact ModularFormClass.analyticAt_cuspFunction_zero
      (ModularForm.translate b.val (mapGL ℝ γ)) hw hΓ
  have he : cuspFunction w (formRatio A f ∣[(0 : ℤ)] γ) =ᶠ[𝓝[≠] 0]
      cuspFunction w (⇑f.val ∣[k] γ) / cuspFunction w (⇑A.val ∣[k] γ) := by
    have hs := ModularForm.div_slash_SL2 k k γ ⇑f.val ⇑A.val
    rw [sub_self] at hs
    change cuspFunction w ((⇑f.val / ⇑A.val) ∣[(0 : ℤ)] γ) =ᶠ[_] _
    rw [hs]
    filter_upwards [self_mem_nhdsWithin] with q hq
    simp [cuspFunction, Function.Periodic.cuspFunction_eq_of_nonzero w _ hq]
  exact ⟨((ha f).meromorphicAt.div (ha A).meromorphicAt).congr he.symm,
    (meromorphicOrderAt_congr he).trans (meromorphicOrderAt_div
      (ha f).meromorphicAt (ha A).meromorphicAt)⟩

/-- The cusp with denominator one contributes at every level and conductor. -/
theorem cuspTerm_pos (K : CharacterKernel χ) : 0 < cuspTerm K.contains := by
  rw [cuspTerm_eq K]
  apply Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
  exact ⟨1, Nat.one_mem_divisors.mpr (NeZero.ne N), by simp⟩

/-- At compatible weights at least three, the Riemann–Roch construction always
has a nonzero holomorphic reference section of the prescribed character. -/
theorem exists_referenceForm (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k) :
    ∃ A : modFormCharSpace k χ.toUnitHom, A ≠ 0 := by
  let K := CharacterKernel.ofCharacter χ
  have h := finrank_modFormCharSpace_eq_cusp_add K hk hp
  have hp' := cuspTerm_pos K
  have : 0 < Module.finrank ℂ (modFormCharSpace k χ.toUnitHom) := by omega
  let := Module.nontrivial_of_finrank_pos this
  exact exists_ne 0

end Trivialization

open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane
open P2MW.S_ModularCurve_LevelN_exists_monoidHom_algEquiv_fixedField_eq_adjoin.ModularCurve.LevelN.GaloisStructure

/-- Dividing by one nonzero reference form realizes every form of this weight
and character as a rational function fixed by the subgroup defining X₀(N). -/
theorem exists_referenceForm_fixedFractions {χ : DirichletCharacter ℂ N} (k : ℕ)
    (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k)
    (E : Type*) [Field E] [Algebra ℂ E] [Algebra (ModularCurve.LevelN.ring N) E]
    [IsScalarTower ℂ (ModularCurve.LevelN.ring N) E] [IsFractionRing (ModularCurve.LevelN.ring N) E] :
    ∃ A : modFormCharSpace (k : ℤ) χ.toUnitHom, A ≠ 0 ∧
      ∀ f : modFormCharSpace (k : ℤ) χ.toUnitHom,
        ∃ a b : ModularCurve.LevelN.ring N, b ≠ 0 ∧ formRatio A f * b.val = a.val ∧
          ∀ γ : Gamma0 N, σHom N E (γ : SL(2, ℤ)) (algebraMap _ E a / algebraMap _ E b) =
            algebraMap _ E a / algebraMap _ E b := by
  obtain ⟨A, hA⟩ := exists_referenceForm (χ := χ) (k := (k : ℤ)) (by exact_mod_cast hk)
    (by simpa using hp)
  refine ⟨A, hA, fun f ↦ ?_⟩
  have hn : A.val ≠ 0 := fun h ↦ hA (Subtype.ext h)
  obtain ⟨a, b, hb, hab⟩ := exists_frickeFraction_of_modForm_ratio k f.val A.val hn
  refine ⟨a, b, hb, hab, fun γ ↦ frickeFraction_fixed_of_invariant E hb hab _ (fun τ ↦ ?_)⟩
  have h := congrFun (formRatio_invariant A f γ⁻¹) τ
  change formRatio A f ((γ : SL(2, ℤ))⁻¹ • τ) = formRatio A f τ
  simpa only [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, Subgroup.coe_inv] using h

variable {F : Type*} [Field F] [Algebra ℂ F] [Algebra.EssFiniteType ℂ F] [IsCurveOver ℂ F]
  [HasCanonicalDivisor (K := ℂ) (F := F)]

/-- On a model of genus `g(X₀(N))`, Riemann–Roch computes the prescribed
divisor space using the degree alone in every higher weight. -/
theorem ell_eq_eulerTerm_of_character_degree (k : ℕ) (hk : 3 ≤ k) (c : ZMod N → Bool)
    (hg : (AlgebraicCurve.genus ℂ F : ℚ) = gamma0Dimension N) {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0) (D : Divisor ℂ F)
    (hD : (D.degree : ℚ) + 1 - AlgebraicCurve.genus ℂ F = eulerTerm k c) :
    (ell D : ℚ) = eulerTerm k c := by
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨rr, hconst⟩ :=
    P2MW.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.AlgebraicCurve.RegularDifferentialsFinrank.riemannRoch_and_constantsAreBase
      (K := ℂ) (F := F)
  have hlarge : 2 * (AlgebraicCurve.genus ℂ F : ℤ) - 2 < D.degree := by
    have h := genus_sub_one_lt_eulerTerm k hk c
    rw [← hg, ← hD] at h
    exact_mod_cast (by linarith : 2 * (AlgebraicCurve.genus ℂ F : ℚ) - 2 < D.degree)
  have hz : (canonicalDivisorOf hω - D).degree < 0 := by
    rw [map_sub, degree_canonicalDivisor_eq_of_riemannRoch rr hconst hω]
    omega
  have he := rr hω D
  rw [ell_eq_zero_of_degree_neg hz, Nat.cast_zero, sub_zero] at he
  rw [← hD]
  exact_mod_cast he

/-- Only the cusp-section comparison is needed in weights at least three.
The complementary divisor automatically has zero Riemann–Roch space. -/
theorem finrank_eq_formula_of_higher_divisor {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (k : ℕ) (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k)
    (hg : (AlgebraicCurve.genus ℂ F : ℚ) = gamma0Dimension N) {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0) (D : Divisor ℂ F)
    (cuspSections : cuspFormsWithCharacter k χ ≃ₗ[ℂ] LSpace D)
    (hD : (D.degree : ℚ) + 1 - AlgebraicCurve.genus ℂ F = eulerTerm k K.contains) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) = formula k K.contains := by
  rw [cuspSections.finrank_eq, formula, ite_eq_left ((parityTest_iff K k).mpr hp)]
  simp only [show k ≠ 2 by omega, false_and, ite_false, zero_add]
  exact ell_eq_eulerTerm_of_character_degree k hk K.contains hg hω D hD

/-- An injection into the predicted divisor space gives the individual
dimension upper bound. This direction only requires constructing the
algebraic function attached to each cusp form. -/
theorem finrank_le_formula_of_higher_divisor {χ : DirichletCharacter ℂ N} (K : CharacterKernel χ)
    (k : ℕ) (hk : 3 ≤ k) (hp : χ (-1) = (-1 : ℂ) ^ k)
    (hg : (AlgebraicCurve.genus ℂ F : ℚ) = gamma0Dimension N) {ω : Ω[F⁄ℂ]} (hω : ω ≠ 0)
    (D : Divisor ℂ F) (cuspSections : cuspFormsWithCharacter k χ →ₗ[ℂ] LSpace D)
    (hinj : Function.Injective cuspSections)
    (hD : (D.degree : ℚ) + 1 - AlgebraicCurve.genus ℂ F = eulerTerm k K.contains) :
    (Module.finrank ℂ (cuspFormsWithCharacter k χ) : ℚ) ≤ formula k K.contains := by
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨_, hc⟩ :=
    P2MW.S_AlgebraicCurve_finite_and_finrank_regularDifferentials_eq_genus.AlgebraicCurve.RegularDifferentialsFinrank.riemannRoch_and_constantsAreBase
      (K := ℂ) (F := F)
  have : FiniteDimensional ℂ (LSpace (0 : Divisor ℂ F)) := by
    rw [show LSpace (0 : Divisor ℂ F) = _ from hc]
    infer_instance
  have : FiniteDimensional ℂ (LSpace D) := finiteDimensional_lSpace D
  rw [formula, ite_eq_left ((parityTest_iff K k).mpr hp)]
  simp only [show k ≠ 2 by omega, false_and, ite_false, zero_add]
  change _ ≤ eulerTerm k K.contains
  rw [← ell_eq_eulerTerm_of_character_degree k hk K.contains hg hω D hD]
  exact_mod_cast LinearMap.finrank_le_finrank_of_injective hinj

end WeightTwoCusps.CharacterDimension
