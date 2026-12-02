module

public import Dimension.Character.Intermediate
public import Dimension.Periods.Descent
public import TauCeti.NumberTheory.ModularForms.Conjugate
import Mathlib.Tactic

/-! # Character multiplicities in weight-two parabolic periods -/

@[expose] public section
noncomputable section
open scoped MatrixGroups ModularForm Manifold
open CongruenceSubgroup UpperHalfPlane ModularCurve ModularCurve.Period Complex
open Matrix.SpecialLinearGroup

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N]

private theorem periodMapOf_eval (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (δ : Γ) : periodMapOf Γ f (Additive.ofMul δ) = periodOf Γ δ f := by
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  obtain ⟨G, hG, hp⟩ := periodMapOf_def Γ f hF
  rw [hp, IsEquivariantPrimitive.periodHom_apply, periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hG]
  rfl

private theorem periodMapOf_eval_add (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (f : CuspForm Γ 2)
    (δ : Additive Γ) : periodMapOf Γ f δ = periodOf Γ δ.toMul f :=
  periodMapOf_eval Γ f δ.toMul

/-- The two inputs give the holomorphic and antiholomorphic period summands. -/
def periodPair (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    CuspForm Γ 2 × CuspForm Γ 2 →ₗ[ℝ] parabolicHoms ℂ Γ ℂ where
  toFun p := ⟨periodMapOf Γ p.1 + (starRingEnd ℂ).toAddMonoidHom.comp (periodMapOf Γ p.2), by
    intro δ hδ
    change periodMapOf Γ p.1 _ + starRingEnd ℂ (periodMapOf Γ p.2 _) = 0
    rw [periodMapOf_mem_parabolicHoms Γ p.1 δ hδ, periodMapOf_mem_parabolicHoms Γ p.2 δ hδ]
    simp⟩
  map_add' p q := by
    apply Subtype.ext
    ext δ
    change periodMapOf Γ (p.1 + q.1) _ + starRingEnd ℂ (periodMapOf Γ (p.2 + q.2) _) =
      (periodMapOf Γ p.1 _ + starRingEnd ℂ (periodMapOf Γ p.2 _)) +
        (periodMapOf Γ q.1 _ + starRingEnd ℂ (periodMapOf Γ q.2 _))
    simp only [periodMapOf_eval_add, map_add]
    abel
  map_smul' r p := by
    apply Subtype.ext
    ext δ
    change periodMapOf Γ (r • p.1) _ + starRingEnd ℂ (periodMapOf Γ (r • p.2) _) =
      r • (periodMapOf Γ p.1 _ + starRingEnd ℂ (periodMapOf Γ p.2 _))
    simp only [periodMapOf_eval_add, LinearMap.map_smul_of_tower,
      Complex.real_smul, map_mul, Complex.conj_ofReal, mul_add]

theorem periodPair_apply (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (f g : CuspForm Γ 2) (δ : Γ) :
    (periodPair Γ (f, g) : Additive Γ →+ ℂ) (Additive.ofMul δ) =
      periodOf Γ δ f + starRingEnd ℂ (periodOf Γ δ g) := by
  change periodMapOf Γ f _ + starRingEnd ℂ (periodMapOf Γ g _) = _
  rw [periodMapOf_eval, periodMapOf_eval]

theorem periodPair_injective (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    Function.Injective (periodPair Γ) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨f, g⟩ h
  have he (δ : Γ) : periodOf Γ δ f + starRingEnd ℂ (periodOf Γ δ g) = 0 := by
    rw [← periodPair_apply]
    exact congrArg (fun φ : parabolicHoms ℂ Γ ℂ ↦ (φ : Additive Γ →+ ℂ) (Additive.ofMul δ)) h
  have vanish (v : CuspForm Γ 2) (hv : ∀ δ : Γ, (periodOf Γ δ v).re = 0) : v = 0 := by
    apply (injective_iff_map_eq_zero _).mp (realPeriods_injective Γ)
    exact Subtype.ext (AddMonoidHom.ext fun δ ↦ (realPeriods_apply Γ v (Additive.toMul δ)).trans (hv _))
  have hadd : f + g = 0 := vanish _ fun δ ↦ by
    simpa [map_add] using congrArg Complex.re (he δ)
  have hsub : Complex.I • (f - g) = 0 := vanish _ fun δ ↦ by
    have hm := congrArg Complex.im (he δ)
    simp [map_smul, Complex.mul_re, map_sub] at hm ⊢
    linarith
  obtain rfl := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left Complex.I_ne_zero)
  have h2 : (2 : ℂ) • f = 0 := by simpa only [two_smul] using hadd
  have hf := (smul_eq_zero.mp h2).resolve_left (by norm_num)
  simp [hf]

theorem periodPair_bijective :
    Function.Bijective (periodPair (Gamma1 N)) := by
  let Γ := Gamma1 N
  obtain ⟨n, _, hb⟩ := exists_basis_parabolicHoms_castAddHom_comp Γ
  obtain ⟨bℂ, _⟩ := hb ℂ
  obtain ⟨bℚ, _⟩ := hb ℚ
  letI := Module.Finite.of_basis bℂ
  have hd := two_mul_finrank_cuspForms_eq_parabolicHoms_of_Gamma_le Γ (N * 2)
    (by have := NeZero.pos N; omega)
    ((CongruenceSubgroup.Gamma_le_Gamma_of_dvd (Nat.dvd_mul_right N 2)).trans
      (CongruenceSubgroup.Gamma_le_Gamma1 N))
  have hr : Module.finrank ℂ (parabolicHoms ℂ Γ ℂ) = Module.finrank ℚ (parabolicHoms ℚ Γ ℚ) := by
    rw [Module.finrank_eq_card_basis bℂ, Module.finrank_eq_card_basis bℚ]
  refine ⟨periodPair_injective _, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp
    (periodPair_injective Γ)⟩
  rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex, hr]
  change 2 * Module.finrank ℂ (CuspForm Γ 2) + 2 * Module.finrank ℂ (CuspForm Γ 2) = _
  omega

/-- Conjugation in `Γ₁(N)` by an element of `Γ₀(N)`. -/
def conjugateLevelOne (g : Gamma0 N) (δ : Gamma1 N) : Gamma1 N :=
  ⟨(g : SL(2, ℤ)) * δ * (g : SL(2, ℤ))⁻¹, Gamma0_normalizes_Gamma1 g δ δ.property⟩

theorem periodOf_diamond (g : Gamma0 N) (δ : Gamma1 N) (f : CuspForm (Gamma1 N) 2) :
    periodOf (Gamma1 N) δ (diamondOpCusp 2 ((Gamma0Map N).toHomUnits g) f) =
      periodOf (Gamma1 N) (conjugateLevelOne g δ) f := by
  let Γ := Gamma1 N
  let γ : SL(2, ℤ) := g.val
  let v := diamondOpCusp 2 ((Gamma0Map N).toHomUnits g) f
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  have hderiv (τ : ℍ) : HasDerivAt ((fun z ↦ F (γ • z)) ∘ ofComplex) (v τ) ↑τ := by
    rw [show v τ = (⇑f ∣[(2 : ℤ)] γ) τ from congrFun (coe_diamondOpCusp 2 _ g rfl f) τ]
    exact P2MW.S_ModularCurve_eq_zero_of_forall_re_periodOf_eq_zero.ModularCurve.PeriodRealInjectivityOf.hasDerivAt_comp_smul
      hF.1 γ τ
  change periodAlongOf Γ UpperHalfPlane.I ((δ : SL(2, ℤ)) • UpperHalfPlane.I) v = _
  rw [P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
    Γ v hderiv UpperHalfPlane.I ((δ : SL(2, ℤ)) • UpperHalfPlane.I)]
  rw [periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hF]
  have hx : (conjugateLevelOne g δ : SL(2, ℤ)) • (γ • UpperHalfPlane.I) =
      γ • ((δ : SL(2, ℤ)) • UpperHalfPlane.I) := by
    change (γ * (δ : SL(2, ℤ)) * γ⁻¹) • (γ • UpperHalfPlane.I) = _
    simp only [← mul_smul, inv_mul_cancel_right]
  simpa only [hx, IsEquivariantPrimitive.period] using hF.2.2.1.sub_eq_period
    (conjugateLevelOne g δ) (γ • UpperHalfPlane.I)

/-- Character-equivariant complex parabolic homomorphisms of `Γ₁(N)`. -/
def characterPeriods (α : (ZMod N)ˣ →* ℂˣ) : Submodule ℂ (parabolicHoms ℂ (Gamma1 N) ℂ) where
  carrier := {φ | ∀ (g : Gamma0 N) (δ : Gamma1 N),
    φ.val (Additive.ofMul (conjugateLevelOne g δ)) =
      (α ((Gamma0Map N).toHomUnits g) : ℂ) * φ.val (Additive.ofMul δ)}
  zero_mem' := by simp
  add_mem' {φ ψ} hφ hψ g δ := by
    change φ.val _ + ψ.val _ = _ * (φ.val _ + ψ.val _)
    rw [hφ, hψ, mul_add]
  smul_mem' c φ hφ g δ := by
    change c * φ.val _ = _ * (c * φ.val _)
    rw [hφ, mul_left_comm]

private theorem conj_character (α : (ZMod N)ˣ →* ℂˣ) (u : (ZMod N)ˣ) :
    starRingEnd ℂ (α u : ℂ) = (α⁻¹ u : ℂ) := by
  rw [← MulChar.ofUnitHom_coe, ← MulChar.ofUnitHom_coe, MulChar.ofUnitHom_inv_eq_star,
    MulChar.star_apply, RCLike.star_def]

private theorem periodPair_covariant_iff (g : Gamma0 N) (z : ℂ) (f h : CuspForm (Gamma1 N) 2) :
    (∀ δ : Gamma1 N, (periodPair (Gamma1 N) (f, h)).val (Additive.ofMul (conjugateLevelOne g δ)) =
      z * (periodPair (Gamma1 N) (f, h)).val (Additive.ofMul δ)) ↔
      diamondOpCusp 2 ((Gamma0Map N).toHomUnits g) f = z • f ∧
      diamondOpCusp 2 ((Gamma0Map N).toHomUnits g) h = starRingEnd ℂ z • h := by
  let D := diamondOpCusp 2 ((Gamma0Map N).toHomUnits g)
  have hmap (δ : Gamma1 N) :
      (periodPair (Gamma1 N) (D f, D h)).val (Additive.ofMul δ) =
        (periodPair (Gamma1 N) (f, h)).val (Additive.ofMul (conjugateLevelOne g δ)) := by
    simp only [periodPair_apply, D, periodOf_diamond]
  have hscalar (δ : Gamma1 N) :
      (periodPair (Gamma1 N) (z • f, starRingEnd ℂ z • h)).val (Additive.ofMul δ) =
        z * (periodPair (Gamma1 N) (f, h)).val (Additive.ofMul δ) := by
    simp [periodPair_apply, mul_add]
  constructor
  · intro hcov
    have heq : (D f, D h) = (z • f, starRingEnd ℂ z • h) :=
      periodPair_injective _ (Subtype.ext (AddMonoidHom.ext fun δ ↦
        (hmap δ.toMul).trans ((hcov δ.toMul).trans (hscalar δ.toMul).symm)))
    exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  · rintro ⟨hf, hh⟩ δ
    rw [← hmap, ← hscalar]
    change D f = _ at hf
    change D h = _ at hh
    rw [hf, hh]

theorem mem_characterPeriods_pair_iff (α : (ZMod N)ˣ →* ℂˣ) (f h : CuspForm (Gamma1 N) 2) :
    periodPair (Gamma1 N) (f, h) ∈ characterPeriods α ↔
      f ∈ cuspFormCharSpace 2 α ∧ h ∈ cuspFormCharSpace 2 α⁻¹ := by
  change (∀ g : Gamma0 N, ∀ δ : Gamma1 N, _ = _) ↔ _
  simp only [periodPair_covariant_iff, conj_character, mem_cuspFormCharSpace_iff,
    diamondOpCuspHom_apply, forall_and]
  constructor
  · rintro ⟨hf, hh⟩
    exact ⟨fun u ↦ (Gamma0Map_toHomUnits_surjective u).elim fun g hg ↦ hg ▸ hf g,
      fun u ↦ (Gamma0Map_toHomUnits_surjective u).elim fun g hg ↦ hg ▸ hh g⟩
  · exact fun ⟨hf, hh⟩ ↦ ⟨fun g ↦ hf _, fun g ↦ hh _⟩

/-- The two character spaces occurring in parabolic cohomology in weight two. -/
def characterPeriodPair (α : (ZMod N)ˣ →* ℂˣ) :
    cuspFormCharSpace 2 α × cuspFormCharSpace 2 α⁻¹ →ₗ[ℝ] characterPeriods α where
  toFun p := ⟨periodPair (Gamma1 N) (p.1.val, p.2.val),
    (mem_characterPeriods_pair_iff α _ _).mpr ⟨p.1.property, p.2.property⟩⟩
  map_add' p q := Subtype.ext ((periodPair (Gamma1 N)).map_add (p.1.val, p.2.val) (q.1.val, q.2.val))
  map_smul' r p := Subtype.ext ((periodPair (Gamma1 N)).map_smul r (p.1.val, p.2.val))

theorem characterPeriodPair_bijective (α : (ZMod N)ˣ →* ℂˣ) :
    Function.Bijective (characterPeriodPair α) := by
  constructor
  · rintro ⟨f, h⟩ ⟨f', h'⟩ he
    have he' : (f.val, h.val) = (f'.val, h'.val) :=
      periodPair_injective _ (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst he')) (Subtype.ext (congrArg Prod.snd he'))
  · rintro ⟨φ, hφ⟩
    obtain ⟨⟨f, h⟩, he⟩ := periodPair_bijective.surjective φ
    obtain ⟨hf, hh⟩ := (mem_characterPeriods_pair_iff α f h).mp (he ▸ hφ)
    exact ⟨(⟨f, hf⟩, ⟨h, hh⟩), Subtype.ext he⟩

private theorem finrank_semilinear {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] (σ : ℂ ≃+* ℂ) (e : V ≃+ W) (he : ∀ z v, e (z • v) = σ z • e v) :
    Module.finrank ℂ V = Module.finrank ℂ W :=
  congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ e σ.bijective he)

/-- In weight two the character multiplicity is half the dimension of the corresponding
space of complex parabolic homomorphisms. -/
theorem finrank_characterPeriods (α : (ZMod N)ˣ →* ℂˣ) :
    Module.finrank ℂ (characterPeriods α) = 2 * Module.finrank ℂ (cuspFormCharSpace 2 α) := by
  have hd := (LinearEquiv.ofBijective _ (characterPeriodPair_bijective α)).finrank_eq
  rw [Module.finrank_prod, finrank_real_of_complex, finrank_real_of_complex, finrank_real_of_complex] at hd
  have hc := finrank_semilinear (starRingAut (R := ℂ)) (CuspForm.conjCharSpace 2 α).toAddEquiv
    (fun z v ↦ (CuspForm.conjCharSpace 2 α).map_smulₛₗ z v)
  omega

/-- Applying a field automorphism to period values conjugates the character. -/
def mapCharacterPeriods (σ : ℂ ≃+* ℂ) (α β : (ZMod N)ˣ →* ℂˣ)
    (hσ : ∀ u, σ (α u : ℂ) = (β u : ℂ)) :
    characterPeriods α →ₛₗ[σ.toRingHom] characterPeriods β where
  toFun φ := ⟨⟨σ.toRingHom.toAddMonoidHom.comp φ.val.val, fun δ hδ ↦ by
    change σ (φ.val.val (Additive.ofMul δ)) = 0
    rw [φ.val.property δ hδ, map_zero]⟩, fun g δ ↦ by
      change σ (φ.val.val _) = (β _ : ℂ) * σ (φ.val.val _)
      rw [φ.property g δ, map_mul, hσ]⟩
  map_add' φ ψ := Subtype.ext (Subtype.ext (AddMonoidHom.ext fun δ ↦ σ.map_add _ _))
  map_smul' c φ := Subtype.ext (Subtype.ext (AddMonoidHom.ext fun δ ↦ σ.map_mul _ _))

/-- In weight two the dimension is invariant under Galois conjugation of character values. -/
theorem finrank_weightTwo_galois (σ : ℂ ≃+* ℂ) (α β : (ZMod N)ˣ →* ℂˣ)
    (hσ : ∀ u, σ (α u : ℂ) = (β u : ℂ)) :
    Module.finrank ℂ (cuspFormCharSpace 2 α) = Module.finrank ℂ (cuspFormCharSpace 2 β) := by
  have hσ' (u) : σ.symm (β u : ℂ) = (α u : ℂ) := σ.symm_apply_eq.mpr (hσ u).symm
  let e : characterPeriods α ≃+ characterPeriods β :=
    { (mapCharacterPeriods σ α β hσ).toAddHom with
      invFun := mapCharacterPeriods σ.symm β α hσ'
      left_inv φ := Subtype.ext (Subtype.ext (AddMonoidHom.ext fun δ ↦ σ.symm_apply_apply _))
      right_inv φ := Subtype.ext (Subtype.ext (AddMonoidHom.ext fun δ ↦ σ.apply_symm_apply _)) }
  have h := finrank_semilinear σ e (fun z v ↦ (mapCharacterPeriods σ α β hσ).map_smulₛₗ z v)
  rw [finrank_characterPeriods, finrank_characterPeriods] at h
  omega

end WeightTwoCusps.CharacterDimension
