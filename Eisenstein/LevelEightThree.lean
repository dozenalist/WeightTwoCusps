module

public import Eisenstein.Weights.«3».Levels.«8».Characters.«3».Basis.Forms
public import Eisenstein.CuspBasis.CuspConstants
public import Eisenstein.CuspProduct.CuspRepresentatives

/-! # The weight-three PARI product sum at level eight

The three columns share a weight-one factor. At denominators 1 and 8 the
weighted sum of their corrected weight-two factors has zero constant term.
At the other denominators a modular form of the specified primitive character
has zero constant term. Thus a modular realization of the weight-one factor
suffices to certify the entire vector.
-/

@[expose] public noncomputable section

namespace WeightTwoCusps.Eisenstein.Weight3.Level8.Char3

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups
open Conrey.Level8.Char3 (character)

/-- The common weight-one Eisenstein factor in the three PARI columns. -/
abbrev weightOneFactor : ℍ → ℂ :=
  productFactor 1 Conrey.Level1.Char1.character character 1

abbrev correction (t : ℕ+) :=
  productFactor 2 Conrey.Level1.Char1.character Conrey.Level1.Char1.character t

abbrev corrections : ℍ → ℂ :=
  productCombination [(7, correction 2), (-7, correction 4), (2, correction 8)]

private theorem factorization : form1 = weightOneFactor * corrections := by
  ext z
  simp [form1, product1, product2, product3, corrections, productCombination, smul_eq_mul,
    weightOneFactor, correction]
  ring

def correctionConstant (d t : ℕ) : ℚ :=
  (-1 / 24) * (1 - (d.gcd t : ℚ)^2 / t)

theorem corrections_boundary :
    PrincipalBoundary 8 2 corrections (fun d ↦
      7 * correctionConstant d 2 + (-7 * correctionConstant d 4 + 2 * correctionConstant d 8)) := by
  have h (t : ℕ+) (ht : (t : ℕ) ∣ 8) :
      PrincipalBoundary 8 2 (correction t) (fun d ↦ correctionConstant d t) :=
    principalBoundaryCorrected t ht
  simpa only [corrections, PNat.val_ofNat, add_zero] using
    principalBoundaryCons (a := 7) (by norm_num : (7 : ℂ) = ((7 : ℚ) : ℂ)) (h 2 (by decide))
      (principalBoundaryCons (a := -7) (by norm_num : (-7 : ℂ) = ((-7 : ℚ) : ℂ)) (h 4 (by decide))
        (principalBoundaryCons (a := 2) (by norm_num : (2 : ℂ) = ((2 : ℚ) : ℂ)) (h 8 (by decide))
          (principalBoundaryNil 8 2)))

private theorem cancellation : ∀ d ∈ (8 : ℕ).divisors, 8 ∣ 8 / d.gcd (8 / d) →
    7 * correctionConstant d 2 +
      (-7 * correctionConstant d 4 + 2 * correctionConstant d 8) = 0 := by
  decide +kernel

/-- The same correction sends every weight-one form of this character into the
weight-three cusp space. Its constants vanish at both singular cusps. -/
theorem correctionProductMembership (f : modFormCharSpace 1 character.toUnitHom) :
    ∃ F : cuspFormsWithCharacter 3 character, (F.val : ℍ → ℂ) = ⇑f.val * corrections := by
  obtain ⟨g, hg, hchar, hb⟩ := corrections_boundary
  have hprod : f.val.mul g ∈ modFormCharSpace 3 character.toUnitHom := by
    simpa using mul_mem_modFormCharSpace f.property hchar
  have hzero (γ : SL(2, ℤ)) : ModularForm.constantTermAt γ (f.val.mul g) = 0 := by
    rw [constantTermAt_mul]
    by_cases h : ModularForm.constantTermAt γ f.val = 0
    · rw [h, zero_mul]
    · have hs := conductor_dvd_of_constantTermAt_ne_zero (χ := character) f γ h
      rw [show character.conductor = 8 from Conrey.Level8.Char3.primitive] at hs
      have hz := cancellation _ (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, by decide⟩) hs
      exact mul_eq_zero.mpr (.inr ((hb γ).trans
        ((congrArg (fun x : ℚ ↦ (x : ℂ)) hz).trans Rat.cast_zero)))
  let F : CuspForm (Gamma1 8) 3 :=
    { (f.val.mul g).toSlashInvariantForm with
      holo' := (f.val.mul g).holo'
      zero_at_cusps' := (ModularForm.isCuspForm_iff _).mp
        ((ModularForm.mem_cuspFormSubmodule_iff_constantTermAt_eq_zero _).mpr hzero) }
  refine ⟨⟨F, (coe_mem_modFormCharSpace_iff _ _ F).mp hprod⟩, ?_⟩
  change (f.val : ℍ → ℂ) * (g : ℍ → ℂ) = _
  rw [hg]

/-- Modularity of the shared weight-one factor with Conrey character 3
implies cuspidality of the PARI weight-three vector at every cusp. -/
theorem membershipOfWeightOne (f : modFormCharSpace 1 character.toUnitHom)
    (hf : (f.val : ℍ → ℂ) = weightOneFactor) :
    ∃ F : cuspFormsWithCharacter 3 character, (F.val : ℍ → ℂ) = form1 := by
  simpa only [hf, ← factorization] using correctionProductMembership f

/-- At infinity the three weighted product constants cancel. -/
theorem coeff_zero : (qExpansion 1 form1).coeff 0 = 0 := by
  eisenstein_product_coeff [form1, product1, product2, product3, Conrey.Level8.Char3.apply_table]
    parity [Conrey.Level8.Char3.at_neg_one]

/-- The PARI normalization gives leading Fourier coefficient one. -/
theorem coeff_one : (qExpansion 1 form1).coeff 1 = 1 := by
  eisenstein_product_coeff [form1, product1, product2, product3, Conrey.Level8.Char3.apply_table]
    parity [Conrey.Level8.Char3.at_neg_one]

theorem corrections_ne_zero : corrections ≠ 0 := by
  intro hz
  have h := coeff_one
  rw [factorization, hz, mul_zero, UpperHalfPlane.qExpansion_zero, map_zero] at h
  exact zero_ne_one h

end WeightTwoCusps.Eisenstein.Weight3.Level8.Char3
