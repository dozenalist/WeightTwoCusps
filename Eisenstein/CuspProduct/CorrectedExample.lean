import Eisenstein.Tactic.CuspProduct
import Eisenstein.Tactic.Coefficient
import Eisenstein.Characters.«3»

/-! # A nonzero weight-six cusp product at level nine -/

set_option linter.privateModule false

noncomputable section

open WeightTwoCusps.Eisenstein TauCeti.EisensteinSeries UpperHalfPlane

private def levelNineIndex : CharIndex 9 4 where
  u := 3
  v := 3
  t := 1
  psi := Conrey.Level3.Char2.character
  phi := Conrey.Level3.Char2.character
  psi_primitive := Conrey.Level3.Char2.primitive
  phi_primitive := Conrey.Level3.Char2.primitive
  parity := by rw [Conrey.Level3.Char2.at_neg_one]; norm_num
  level_dvd := by decide

-- The conductor-three factors allow only denominator 3 among the divisors of 9.
-- At these cusps the weight-two correction vanishes since gcd(3, 9)² = 9.
example : CorrectedCuspSupports 9 levelNineIndex := by eisenstein_cusp_product

private def levelNineCusp := correctedProductCuspForm 9 levelNineIndex

-- At infinity the correction has constant -8 and the other factor starts with q.
example : (qExpansion 1 (levelNineCusp.val : _ → ℂ)).coeff 1 = -8 := by
  change (qExpansion 1 ((correctedE2 9 : _ → ℂ) * ⇑(levelNineIndex.form (by decide)))).coeff 1 = -8
  eisenstein_coeff [levelNineIndex]

open scoped MatrixGroups
open WeightTwoCusps CongruenceSubgroup

-- The generic constructor also obtains the character and all-cusp proofs from the context.
example {N : ℕ} [NeZero N] {p q : ℤ}
    (f : ModularForm (Gamma1 N) p) (g : ModularForm (Gamma1 N) q)
    (χ ψ : DirichletCharacter ℂ N)
    (hf : f ∈ modFormCharSpace p χ.toUnitHom) (hg : g ∈ modFormCharSpace q ψ.toUnitHom)
    (h : ∀ γ : SL(2, ℤ), ModularForm.constantTermAt γ f = 0 ∨ ModularForm.constantTermAt γ g = 0) :
    cuspFormsWithCharacter (p + q) (χ * ψ) :=
  cuspProductOfForms f g χ ψ
