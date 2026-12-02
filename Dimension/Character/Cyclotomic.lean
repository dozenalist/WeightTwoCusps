module

public import Dimension.Character.Inversion
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

/-! # Galois conjugacy of characters with the same kernel -/

@[expose] public noncomputable section

namespace WeightTwoCusps.CharacterDimension

/-- Extend a coefficient automorphism by fixing a transcendence basis, then pass
to the algebraic closure. -/
theorem exists_complex_aut_extending (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K ℂ
  let v : s → ℂ := Subtype.val
  let A := Algebra.adjoin K (Set.range v)
  let e : MvPolynomial s K ≃ₐ[K] A := hs.1.aevalEquiv
  let t : A ≃+* A := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  have ht (x : K) : t (algebraMap K A x) = algebraMap K A (σ x) := by
    simp [t, AlgEquiv.commutes]
    exact e.commutes (σ x)
  let : IsAlgClosure A ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ t, fun x ↦ ?_⟩
  rw [IsScalarTower.algebraMap_apply K A ℂ x, IsAlgClosure.equivOfEquiv_algebraMap, ht,
    ← IsScalarTower.algebraMap_apply]

/-- Coprime powers of the roots of unity are realized simultaneously by a field
automorphism of the complex numbers. -/
theorem exists_complex_aut_pow (m r : ℕ) [NeZero m] (hr : r.Coprime m) :
    ∃ τ : ℂ ≃+* ℂ, ∀ z : ℂ, z ^ m = 1 → τ z = z ^ r := by
  let K := CyclotomicField m ℚ
  letI : Algebra ℚ K := CyclotomicField.algebra m ℚ
  have : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  let : IsCyclotomicExtension {m} ℚ K := CyclotomicField.isCyclotomicExtension m ℚ
  let : Algebra K ℂ := (IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom.toAlgebra
  let ζ := IsCyclotomicExtension.zeta m ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec m ℚ K
  have hprim : IsPrimitiveRoot (ζ ^ r) m := hζ.pow_of_coprime r hr
  let σ := IsCyclotomicExtension.fromZetaAut hprim (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  have hσ : σ ζ = ζ ^ r := IsCyclotomicExtension.fromZetaAut_spec _ _
  obtain ⟨τ, hτ⟩ := exists_complex_aut_extending K σ.toRingEquiv
  refine ⟨τ, fun z hz ↦ ?_⟩
  have hc : IsPrimitiveRoot (algebraMap K ℂ ζ) m := hζ.map_of_injective (algebraMap K ℂ).injective
  obtain ⟨i, _, rfl⟩ := hc.eq_pow_of_pow_eq_one hz
  rw [map_pow, hτ]
  change (algebraMap K ℂ (σ ζ)) ^ i = _
  rw [hσ, map_pow, pow_right_comm]

theorem exists_complex_aut_of_ker_eq {N : ℕ} [NeZero N] (α β : (ZMod N)ˣ →* ℂˣ)
    (heq : α.ker = β.ker) : ∃ τ : ℂ ≃+* ℂ, ∀ u, τ (α u : ℂ) = (β u : ℂ) := by
  classical
  have hab := (ker_le_ker_iff_mem_zpowers α β).mp heq.le
  have hba := (ker_le_ker_iff_mem_zpowers β α).mp heq.ge
  have ho := Nat.dvd_antisymm (orderOf_dvd_of_mem_zpowers hab) (orderOf_dvd_of_mem_zpowers hba)
  obtain ⟨r, rfl⟩ := (isOfFinOrder_of_finite α).mem_powers_iff_mem_zpowers.mpr hab
  have hp := orderOf_pos α
  have : NeZero (orderOf α) := ⟨hp.ne'⟩
  have hg : r.Coprime (orderOf α) := by
    rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one]
    by_contra h
    rw [orderOf_pow] at ho
    have hpos := Nat.gcd_pos_of_pos_left r hp
    exact (Nat.div_lt_self hp (by omega : 1 < (orderOf α).gcd r)).ne ho
  obtain ⟨τ, hτ⟩ := exists_complex_aut_pow (orderOf α) r hg
  refine ⟨τ, fun u ↦ ?_⟩
  have hpow : (α u : ℂ) ^ orderOf α = 1 := by
    simpa only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one]
      using congrArg (fun β : (ZMod N)ˣ →* ℂˣ ↦ (β u : ℂ)) (pow_orderOf_eq_one α)
  simpa only [MonoidHom.pow_apply, Units.val_pow_eq_pow_val] using hτ _ hpow

end WeightTwoCusps.CharacterDimension
