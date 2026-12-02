module

public import Dimension.Character.Input
public import Eisenstein.WeightTwo

/-! # Eisenstein products in PARI's normalization

The Conrey character tables, cyclotomic coordinates, factors and Hecke translates in
`eisenstein_product_basis.gp` have the following interpretations on the upper half-plane.
The columns of its coordinate matrix specify linear combinations of these functions.
-/

@[expose] public section

namespace WeightTwoCusps.Eisenstein

open UpperHalfPlane

/-- Read the exponent at the least nonnegative residue, modulo the order of the roots used. -/
def residueExponent (m : ℕ) {N : ℕ} (xs : List ℕ) (a : ZMod N) : ZMod m :=
  xs.getD a.val 0

/-- Build a character on units by checking the finite exponent table at one and at products
of coprime residues. Entries at nonunits do not enter the character. -/
def exponentTableHom (N m : ℕ) [NeZero N] [NeZero m] (xs : List ℕ)
    (hone : residueExponent m xs (1 : ZMod N) = 0)
    (hmul : ∀ a b : ZMod N, a.val.Coprime N → b.val.Coprime N →
      residueExponent m xs (a * b) = residueExponent m xs a + residueExponent m xs b) :
    (ZMod N)ˣ →* Multiplicative (ZMod m) where
  toFun a := Multiplicative.ofAdd (residueExponent m xs (a : ZMod N))
  map_one' := congrArg Multiplicative.ofAdd hone
  map_mul' a b := congrArg Multiplicative.ofAdd
    (hmul a b (ZMod.val_coe_unit_coprime a) (ZMod.val_coe_unit_coprime b))

/-- The dimension kernel and PARI coordinates use the same positive complex root. -/
theorem exponentEmbedding_eq_stdAddChar (m : ℕ) [NeZero m] (j : ZMod m) :
    ((CharacterKernel.exponentEmbedding m (Multiplicative.ofAdd j) : ℂˣ) : ℂ) =
      ZMod.stdAddChar j := rfl

/-- All positive Fourier indices can read the same character value table after
reduction modulo the character's level. -/
theorem characterOfExponents_apply_nat {N m : ℕ} [NeZero N] [NeZero m] (xs : List ℕ)
    (hone hmul) (n : ℕ) :
    CharacterKernel.characterOfExponents (exponentTableHom N m xs hone hmul) (n : ZMod N) =
      if n.Coprime N then ZMod.stdAddChar (residueExponent m xs (n : ZMod N)) else 0 := by
  split_ifs with h
  · let u := ZMod.unitOfCoprime n h
    change CharacterKernel.characterOfExponents _ (u : ZMod N) = _
    rw [CharacterKernel.characterOfExponents, MulChar.ofUnitHom_coe]
    rfl
  · exact MulChar.map_nonunit _ (fun hu ↦ h ((ZMod.isUnit_iff_coprime n N).mp hu))

theorem characterOfExponents_apply {N m : ℕ} [NeZero N] [NeZero m] (xs : List ℕ)
    (hone hmul) (a : ZMod N) :
    CharacterKernel.characterOfExponents (exponentTableHom N m xs hone hmul) a =
      if a.val.Coprime N then ZMod.stdAddChar (residueExponent m xs a) else 0 := by
  simpa only [ZMod.natCast_zmod_val] using
    characterOfExponents_apply_nat xs hone hmul a.val

theorem stdAddChar_natCast (m j : ℕ) [NeZero m] :
    ZMod.stdAddChar (j : ZMod m) = ZMod.stdAddChar (1 : ZMod m) ^ j := by
  simpa using (ZMod.stdAddChar (N := m)).map_nsmul_eq_pow j (1 : ZMod m)

theorem characterOfExponents_apply_table {N m : ℕ} [NeZero N] [NeZero m] (xs : List ℕ)
    (hone hmul) (a : ZMod N) :
    CharacterKernel.characterOfExponents (exponentTableHom N m xs hone hmul) a =
      if a.val.Coprime N then ZMod.stdAddChar (1 : ZMod m) ^ xs.getD a.val 0 else 0 := by
  rw [characterOfExponents_apply]
  simp only [residueExponent, stdAddChar_natCast]

theorem character_neg_one_even {N : ℕ} {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (h : K.contains (-1) = true) : χ (-1) = 1 :=
  (K.mem_iff (-1)).mp h

theorem character_neg_one_odd {N : ℕ} {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) (h : K.contains (-1) = false) : χ (-1) = -1 := by
  refine χ.even_or_odd.resolve_left fun he ↦ ?_
  exact Bool.noConfusion (h.symm.trans ((K.mem_iff (-1)).mpr he))

noncomputable section

/-- Evaluate an ascending list of rational polynomial coefficients at
`exp(2πi/m)`, PARI's chosen complex embedding. -/
def cyclotomicValue (m : ℕ) [NeZero m] (coeffs : List ℚ) : ℂ :=
  coeffs.foldr (fun c x ↦ (c : ℂ) + ZMod.stdAddChar (1 : ZMod m) * x) 0

variable {u v : ℕ} [NeZero u] [NeZero v]

open Classical in
/-- PARI places `α` on the weighted divisor. At weight two the conductor-one pair
denotes the corrected series `(-1/24)(E₂(z) - t E₂(tz))`. -/
def productFactor (k : ℕ+) (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u)
    (t : ℕ+) : ℍ → ℂ :=
  if (k : ℕ) = 2 ∧ v = 1 ∧ u = 1 then
    (-1 / 24 : ℂ) • (TauCeti.EisensteinSeries.correctedE2 (t : ℕ) : ℍ → ℂ)
  else if h : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ) then series k β α t h else 0

/-- Every factor, including the weight-two correction, is analytic at the origin
of the q-disc. -/
theorem analyticAt_cuspFunction_productFactor (k : ℕ+) (α : DirichletCharacter ℂ v)
    (β : DirichletCharacter ℂ u) (t : ℕ+) :
    AnalyticAt ℂ (cuspFunction 1 (productFactor k α β t)) 0 := by
  classical
  unfold productFactor
  split_ifs with hcorr hpar
  · have ha := ModularFormClass.analyticAt_cuspFunction_zero
      (TauCeti.EisensteinSeries.correctedE2 (t : ℕ)) one_pos
      (TauCeti.one_mem_strictPeriods_Gamma0_map (t : ℕ))
    rw [UpperHalfPlane.cuspFunction_smul ha.continuousAt]
    exact analyticAt_const.smul ha
  · exact analyticAt_cuspFunction_series k β α t hpar
  · change AnalyticAt ℂ (Function.Periodic.cuspFunction 1 (0 : ℂ → ℂ)) 0
    rw [Function.Periodic.cuspFunction_zero]
    exact analyticAt_const

theorem qExpansion_productFactor_coeff (k : ℕ+) (α : DirichletCharacter ℂ v)
    (β : DirichletCharacter ℂ u) (t : ℕ+)
    (hcorr : ¬ ((k : ℕ) = 2 ∧ v = 1 ∧ u = 1))
    (hpar : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (n : ℕ) :
    (qExpansion 1 (productFactor k α β t)).coeff n = fourierCoeff k β α t n := by
  simpa [productFactor, hcorr, hpar] using qExpansion_series_coeff k β α t hpar n

/-- In weights at least three this factor is the bundled, level-raised modular form
whenever the weighted-divisor character is primitive. -/
theorem productFactor_eq_raised {N : ℕ} [NeZero N] (k : ℕ+)
    (α : DirichletCharacter ℂ v) (β : DirichletCharacter ℂ u) (t : ℕ+)
    (hk : 3 ≤ ((k : ℕ) : ℤ)) (hN : (t : ℕ) * (u * v) ∣ N)
    (hpar : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ)) (hα : α.IsPrimitive) :
    productFactor k α β t = ⇑(TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMFRaise
      β α t hk hN) := by
  have h₂ : (k : ℕ) ≠ 2 := by omega
  simpa [productFactor, h₂, hpar] using series_eq_raised k t β α hk hN hpar hα

theorem qExpansion_productFactor_corrected (α β : DirichletCharacter ℂ 1) (t : ℕ+) :
    qExpansion 1 (productFactor 2 α β t) =
      (-1 / 24 : ℂ) • qExpansion 1 (TauCeti.EisensteinSeries.correctedE2 (t : ℕ)) := by
  simp only [productFactor, show ((2 : ℕ+) : ℕ) = 2 from rfl, and_self, ite_true]
  exact UpperHalfPlane.qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero
    _ one_pos (TauCeti.one_mem_strictPeriods_Gamma0_map (t : ℕ))) _

/-- The point `(az+b)/d` for a translate in the GP formula. -/
def productArgument (a : ℕ+) (b : ℕ) (d : ℕ+) (z : ℍ) : ℍ :=
  ⟨((a : ℕ) * (z : ℂ) + b) / (d : ℕ),
    by simpa [Complex.mul_im] using
      div_pos (mul_pos (Nat.cast_pos.mpr a.pos : (0 : ℝ) < (a : ℕ)) z.im_pos)
        (Nat.cast_pos.mpr d.pos)⟩

/-- Column `[p,F,H]` from `ep_basis`. For a split prime `p ≡ 1 mod N`, the
second branch is the classical `T_p` formula in the normalization of `ep_terms`. -/
def productColumn (weight : ℕ) (p : ℕ+) (left right : ℍ → ℂ) : ℍ → ℂ :=
  if p = 1 then left * right else fun z ↦
    (p : ℕ) ^ (weight - 1) * (left * right) (productArgument p 0 1 z) +
      (∑ b ∈ Finset.range (p : ℕ), (left * right) (productArgument 1 b p z)) / (p : ℕ)

@[simp] theorem productColumn_one (weight : ℕ) (left right : ℍ → ℂ) :
    productColumn weight 1 left right = left * right := by simp [productColumn]

/-- Ordinary product columns have the Cauchy product of the two factor expansions. -/
theorem qExpansion_productColumn_one (weight : ℕ) {left right : ℍ → ℂ}
    (hl : AnalyticAt ℂ (cuspFunction 1 left) 0)
    (hr : AnalyticAt ℂ (cuspFunction 1 right) 0) :
    qExpansion 1 (productColumn weight 1 left right) =
      qExpansion 1 left * qExpansion 1 right := by
  rw [productColumn_one, UpperHalfPlane.qExpansion_mul hl hr]

theorem analyticAt_cuspFunction_productColumn_one (weight : ℕ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    AnalyticAt ℂ (cuspFunction 1 (productColumn weight 1 f g)) 0 := by
  rw [productColumn_one, UpperHalfPlane.cuspFunction_mul hf.continuousAt hg.continuousAt]
  exact hf.mul hg

theorem qExpansion_productColumn_one_coeff (weight n : ℕ) {f g : ℍ → ℂ}
    (hf : AnalyticAt ℂ (cuspFunction 1 f) 0) (hg : AnalyticAt ℂ (cuspFunction 1 g) 0) :
    (qExpansion 1 (productColumn weight 1 f g)).coeff n =
      ∑ i ∈ Finset.range (n + 1), (qExpansion 1 f).coeff i * (qExpansion 1 g).coeff (n - i) := by
  rw [qExpansion_productColumn_one weight hf hg, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- A basis expression uses one cyclotomic scalar for each nonzero entry of its
coordinate column, in the same order as the products returned by the script. -/
def productCombination (terms : List (ℂ × (ℍ → ℂ))) : ℍ → ℂ :=
  (terms.map fun t ↦ t.1 • t.2).sum

private theorem analyticAt_cuspFunction_zero_fun :
    AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0 := by
  change AnalyticAt ℂ (Function.Periodic.cuspFunction 1 (0 : ℂ → ℂ)) 0
  rw [Function.Periodic.cuspFunction_zero]
  exact analyticAt_const

theorem analyticAt_cuspFunction_productCombination (terms : List (ℂ × (ℍ → ℂ)))
    (h : ∀ t ∈ terms, AnalyticAt ℂ (cuspFunction 1 t.2) 0) :
    AnalyticAt ℂ (cuspFunction 1 (productCombination terms)) 0 := by
  induction terms with
  | nil => exact analyticAt_cuspFunction_zero_fun
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have hs := ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')
    have hsm : AnalyticAt ℂ (cuspFunction 1 (t.1 • t.2)) 0 := by
      rw [UpperHalfPlane.cuspFunction_smul ht.continuousAt]
      exact analyticAt_const.smul ht
    change AnalyticAt ℂ (cuspFunction 1 (t.1 • t.2 + productCombination ts)) 0
    rw [UpperHalfPlane.cuspFunction_add hsm.continuousAt hs.continuousAt]
    exact hsm.add hs

theorem qExpansion_productCombination (terms : List (ℂ × (ℍ → ℂ)))
    (h : ∀ t ∈ terms, AnalyticAt ℂ (cuspFunction 1 t.2) 0) :
    qExpansion 1 (productCombination terms) =
      (terms.map fun t ↦ t.1 • qExpansion 1 t.2).sum := by
  induction terms with
  | nil => exact UpperHalfPlane.qExpansion_zero 1
  | cons t ts ih =>
    have ht := h t List.mem_cons_self
    have hts := fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')
    have hs := analyticAt_cuspFunction_productCombination ts hts
    have hsm : AnalyticAt ℂ (cuspFunction 1 (t.1 • t.2)) 0 := by
      rw [UpperHalfPlane.cuspFunction_smul ht.continuousAt]
      exact analyticAt_const.smul ht
    change qExpansion 1 (t.1 • t.2 + productCombination ts) = _
    rw [UpperHalfPlane.qExpansion_add hsm hs, UpperHalfPlane.qExpansion_smul ht, ih hts]
    rfl

end

end WeightTwoCusps.Eisenstein
