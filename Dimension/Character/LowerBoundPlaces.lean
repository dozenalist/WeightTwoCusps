module

public import Dimension.FLT.Definitions.Def_AlgebraicCurve_AdelicIndex
public import Dimension.FLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Basic

/-! # Comparing the two function-field place models

The FLT library represents a place by its discrete valuation ring. TauCeti
represents it by the normalized valuation. Passing between these records
identifies their divisors and their Riemann–Roch spaces.
-/

@[expose] public noncomputable section

open AlgebraicCurve

namespace WeightTwoCusps.CharacterDimension

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The valuation ring underlying a TauCeti place. -/
def toDivisorPlace (p : TauCeti.Place K F) : Place K F where
  toValuationSubring := p.integers
  algebraMap_mem' := p.algebraMap_mem_integers
  ne_top' := p.integers_ne_top
  isPrincipalIdealRing' := inferInstance

/-- The normalized adic valuation attached to a discrete valuation ring. -/
def toNormalizedPlace (v : Place K F) : TauCeti.Place K F where
  valuation := v.adicValuation
  valuation_surjective := v.heightOneSpectrum.valuation_surjective F
  isTrivialOn := inferInstance

/-- A place specified by its DVR is equivalent to a normalized valuation. -/
def normalizedPlaceEquiv : Place K F ≃ TauCeti.Place K F where
  toFun := toNormalizedPlace
  invFun := toDivisorPlace
  left_inv v := Place.ext (by
    change (toNormalizedPlace v).integers = v.toValuationSubring
    rw [TauCeti.Place.integers_def]
    exact v.adicValuation_valuationSubring)
  right_inv p := TauCeti.Place.integers_injective (by
    rw [TauCeti.Place.integers_def]
    exact (toDivisorPlace p).adicValuation_valuationSubring)

theorem normalizedPlaceEquiv_ord (v : Place K F) (f : F) :
    (normalizedPlaceEquiv v).ord f = v.ord f := by
  rw [TauCeti.Place.ord_def]
  rfl

/-- Transfer a divisor by identifying its normalized places. -/
def toFunctionFieldDivisor (D : Divisor K F) : TauCeti.Divisor K F :=
  Finsupp.equivMapDomain normalizedPlaceEquiv D

theorem normalizedPlaceEquiv_degree (v : Place K F) :
    (normalizedPlaceEquiv v).degree = v.deg := by
  obtain ⟨p, rfl⟩ := normalizedPlaceEquiv.symm.surjective v
  rw [Equiv.apply_symm_apply, TauCeti.Place.degree_eq_finrank]
  rfl

theorem degree_toFunctionFieldDivisor (D : Divisor K F) :
    TauCeti.Divisor.degree (toFunctionFieldDivisor D) = D.degree := by
  induction D using Finsupp.induction_linear with
  | zero => simp [toFunctionFieldDivisor]
  | add D E hD hE =>
    have he : toFunctionFieldDivisor (D + E) =
        toFunctionFieldDivisor D + toFunctionFieldDivisor E := by ext; rfl
    rw [he, map_add, map_add, hD, hE]
  | single p n =>
    simp only [toFunctionFieldDivisor, Finsupp.equivMapDomain_single, Divisor.degree_single,
      TauCeti.Divisor.degree_single, normalizedPlaceEquiv_degree]

/-- The coefficientwise transport preserves the Riemann–Roch submodule verbatim. -/
theorem riemannRochSpace_toFunctionFieldDivisor (D : Divisor K F) :
    TauCeti.riemannRochSpace (toFunctionFieldDivisor D) = LSpace D := by
  ext f
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [TauCeti.mem_riemannRochSpace_iff_neg_le_ord hf, mem_riemannRochSpace_iff]
  simp only [or_iff_right hf]
  constructor
  · intro h v
    simpa only [toFunctionFieldDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, normalizedPlaceEquiv_ord]
      using h (normalizedPlaceEquiv v)
  · intro h p
    obtain ⟨v, rfl⟩ := normalizedPlaceEquiv.surjective p
    simpa only [toFunctionFieldDivisor, TauCeti.AlgebraicGeometry.WeilDivisor.coeff,
      Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply, normalizedPlaceEquiv_ord]
      using h v

end WeightTwoCusps.CharacterDimension
