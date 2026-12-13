module

public import Eisenstein.CuspBasis.Search.Soundness
public import Eisenstein.CuspBasis.Search.CharacterPhase
public import Eisenstein.CuspBasis.Search.FourierSemantics
import all Eisenstein.CuspBasis.Search.FourierSemantics
import TauCeti.NumberTheory.ModularForms.TrivialNebentypus

/-! # Realizing the selected native columns in their actual nebentypus space -/

public noncomputable section

open UpperHalfPlane DirichletCharacter

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private structure FactorModel (N m : ℕ) [NeZero N] [NeZero m] (tables : Tables) (f : Factor) where
  character : DirichletCharacter ℂ N
  form : CharacterRealization (f.weight : ℤ) character (factorFunction (tableCharacter tables) f)
  coeff (l i : ℕ) (hi : i ≤ l) :
    cyclotomicValue m (factorReference (.ofOrder m tables) f l)[i]! =
      (qExpansion 1 (factorFunction (tableCharacter tables) f)).coeff i
  value (u : (ZMod N)ˣ) : character u = ZMod.stdAddChar (1 : ZMod m) ^
    (commonExponent m tables[f.beta]! (u : ZMod N).val +
      commonExponent m tables[f.alpha]! (u : ZMod N).val)

private def unitFactorModel {N m : ℕ} [NeZero N] [NeZero m] {tables : Tables}
    (h : LabelLaws m (1, 1) tables[(1, 1)]!) : FactorModel N m tables Factor.unit := by
  let F : ModularForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 0 := 1
  let G := ModularForm.restrict (CongruenceSubgroup.Gamma1_map_le_Gamma0_map N) F
  let form : CharacterRealization 0 (1 : DirichletCharacter ℂ N) (1 : ℍ → ℂ) := by
    refine ⟨⟨G, ?_⟩, rfl⟩
    have eq : (1 : DirichletCharacter ℂ N).toUnitHom = 1 := by ext; simp
    rw [eq]
    exact TauCeti.restrict_mem_modFormCharSpace_one F
  refine ⟨1, form, ?_, ?_⟩
  · intro l i hi
    have hi' := Nat.lt_succ_of_le hi
    by_cases e : i = 0 <;>
      simp [Factor.unit, factorFunction, factorReference, indexWindow_eq, getElem!_pos, hi',
        Array.getElem_range, e, qExpansion_one, PowerSeries.coeff_one, cyclotomicValue]
  · intro u
    simp [Factor.unit, commonExponent, h.principal_exponent]

private def realizeFactor {N m : ℕ} [NeZero N] [NeZero m] {tables : Tables} (f : Factor)
    (hf : FactorLaws N tables f) (ha : LabelLaws m f.alpha tables[f.alpha]!)
    (hb : LabelLaws m f.beta tables[f.beta]!) : FactorModel N m tables f := by
  obtain ⟨weight, ht, hn, hpar⟩ := hf
  by_cases hw : 0 < f.weight
  case neg =>
    obtain rfl := weight.resolve_left hw
    exact unitFactorModel ha
  letI : NeZero f.alpha.1 := ⟨ha.2.1.ne'⟩
  letI : NeZero f.beta.1 := ⟨hb.2.1.ne'⟩
  letI : NeZero (labelData m tables f.alpha).level := (inferInstance : NeZero f.alpha.1)
  letI : NeZero (labelData m tables f.beta).level := (inferInstance : NeZero f.beta.1)
  let k : ℕ+ := ⟨f.weight, hw⟩
  let t : ℕ+ := ⟨f.dilation, ht⟩
  let α := tableCharacter tables f.alpha
  let β := tableCharacter tables f.beta
  have signEq : β (-1) * α (-1) = (-1 : ℂ) ^ (k : ℕ) := by
    rw [hb.presents.minusOne, ha.presents.minusOne, ← pow_add,
      neg_one_pow_eq_pow_mod_two, show (_ : ℕ) % 2 = (k : ℕ) % 2 from hpar,
      ← neg_one_pow_eq_pow_mod_two]
  let R := productFactorRealization β α k t hn signEq hb.primitive ha.primitive
  have fun_eq : factorFunction (tableCharacter tables) f = productFactor k α β t := by
    rw [factorFunction, ite_eq_right hw.ne', dite_eq_right ha.2.1.ne', dite_eq_right hb.2.1.ne']
    rw [show f.weight.toPNat' = k from PNat.coe_toPNat' k,
      show f.dilation.toPNat' = t from PNat.coe_toPNat' t]
  refine ⟨_, ⟨R.val, R.property.trans fun_eq.symm⟩, ?_, ?_⟩
  · intro l i hi
    have corr : (f.weight = 2 ∧ f.alpha = (1,1) ∧ f.beta = (1,1)) ↔
        ((k : ℕ) = 2 ∧ f.alpha.1 = 1 ∧ f.beta.1 = 1) :=
      ⟨fun h ↦ ⟨h.1, congrArg Prod.fst h.2.1, congrArg Prod.fst h.2.2⟩,
       fun h ↦ ⟨h.1, Prod.ext h.2.1 (ha.2.2.2.2.1 h.2.1),
         Prod.ext h.2.2 (hb.2.2.2.2.1 h.2.2)⟩⟩
    rw [fun_eq, qExpansion_productFactorCoefficient k α β t signEq]
    exact factorReference_spec tables f k t rfl rfl (labelData m tables f.alpha)
      (labelData m tables f.beta) ha.data_eq hb.data_eq corr α β ha.value hb.value l i hi
  · exact tableFactorCharacter_apply (dvd_of_mul_left_dvd hn) ha hb

private theorem hecke_modular_coeff {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {p : ℕ+} (hk : 0 < k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (f : modFormCharSpace (k : ℤ) χ.toUnitHom) (n : ℕ) :
    (qExpansion 1 (splitHeckeColumn hp f).val).coeff n =
      heckeValue k p (fun i ↦ (qExpansion 1 f.val).coeff i) n := by
  have eq : (f.val : ℍ → ℂ) = (f.val : ℍ → ℂ) * 1 := (mul_one _).symm
  have a := qExpansion_productColumn_split_coeff hk hp hs f eq n
  rw [productColumn_eq_heckeTNat hk hp hs f eq, mul_one] at a
  simpa only [splitHeckeColumn, heckeValue, ite_eq_right hp.ne_one] using a

private def realizeColumn {N m k : ℕ} [NeZero N] [NeZero m] {tables : Tables}
    {χ : DirichletCharacter ℂ N} {target : Character} (hc : target.Presents χ)
    (ht : target.order ∣ m) {p : ℕ+} (hk : 0 < k) (hp : (p : ℕ).Prime)
    (hs : ((p : ℕ) : ZMod N) = 1) (c : ProductColumn)
    (laws : ProductLaws N k m p tables target c)
    (labels : ∀ l ∈ c.labels, LabelLaws m l tables[l]!) :
    {F : CharacterRealization (k : ℤ) χ (c.toFunction k (tableCharacter tables)) //
      ∀ (q : ℕ+) l i, i ≤ l → cyclotomicValue m (columnReference (.ofOrder m tables) c l q)[i]! =
        heckeValue k q (fun n ↦ (qExpansion 1 F.val.val).coeff n) i} := by
  obtain ⟨hw, hq, hl, hr, he⟩ := laws
  let A := realizeFactor c.factors.left hl (labels _ (by simp [ProductColumn.labels]))
    (labels _ (by simp [ProductColumn.labels]))
  let B := realizeFactor c.factors.right hr (labels _ (by simp [ProductColumn.labels]))
    (labels _ (by simp [ProductColumn.labels]))
  have chars : A.character * B.character = χ := by
    apply MulChar.ext
    intro u
    have cop := ZMod.val_coe_unit_coprime u
    have character := hc.eval_common ht _ cop
    rw [ZMod.natCast_zmod_val] at character
    rw [MulChar.mul_apply, A.value, B.value, ← pow_add, character, ← stdAddChar_natCast,
      ← stdAddChar_natCast]
    exact congrArg _ ((ZMod.natCast_eq_natCast_iff ..).2 (he ⟨_, ZMod.val_lt _⟩ cop))
  let q := c.prime.toPNat'
  have hqpos : 0 < c.prime := hq.elim (fun e ↦ e ▸ Nat.zero_lt_one) (fun e ↦ e ▸ p.pos)
  have qval : (q : ℕ) = c.prime := PNat.toPNat'_coe hqpos
  have admissible : q = 1 ∨ ((q : ℕ).Prime ∧ ((q : ℕ) : ZMod N) = 1) := by
    rcases hq with e | e
    · exact Or.inl (Subtype.ext (qval.trans e))
    · rw [qval, e]; exact Or.inr ⟨hp, hs⟩
  have weights : (c.factors.left.weight : ℤ) + c.factors.right.weight = (k : ℤ) := by
    exact_mod_cast hw
  let R := realizedProductColumn weights hk A.form B.form q admissible
  let R' : CharacterRealization (k : ℤ) χ (c.toFunction k (tableCharacter tables)) := chars ▸ R
  refine ⟨R', ?_⟩
  intro outer l i hi
  let f := factorFunction (tableCharacter tables) c.factors.left
  let g := factorFunction (tableCharacter tables) c.factors.right
  let series (i : ℕ) := ∑ j ∈ Finset.range (i+1),
    (qExpansion 1 f).coeff j * (qExpansion 1 g).coeff (i-j)
  have hf : AnalyticAt ℂ (cuspFunction 1 f) 0 := by
    rw [show f = _ from A.form.property.symm]
    exact ModularFormClass.analyticAt_cuspFunction_zero A.form.val.val one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  have hg : AnalyticAt ℂ (cuspFunction 1 g) 0 := by
    rw [show g = _ from B.form.property.symm]
    exact ModularFormClass.analyticAt_cuspFunction_zero B.form.val.val one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)
  have conv (n : ℕ) : (qExpansion 1 (f*g)).coeff n = series n := by
    rw [← productColumn_one k, qExpansion_productColumn_one_coeff k n hf hg]
  have col := columnReference_spec tables c outer q qval.symm l i hi _ _ A.coeff B.coeff
  change cyclotomicValue m (columnReference (.ofOrder m tables) c l outer)[i]! =
    heckeValue _ outer (heckeValue _ q series) i at col
  rw [hw] at col
  rw [col, R'.property]
  apply congrArg (fun v ↦ heckeValue k outer v i)
  funext n
  change heckeValue k q series n = (qExpansion 1 (productColumn k q f g)).coeff n
  rcases admissible with e | ⟨hq', hs'⟩
  · rw [e, productColumn_one, conv]; simp [heckeValue]
  · let P := realizedProductColumn weights hk A.form B.form 1 (Or.inl rfl)
    have eq : (P.val.val : ℍ → ℂ) = f*g := P.property.trans (productColumn_one ..)
    rw [qExpansion_productColumn_split_coeff hk hq' hs' P.val eq, conv, conv, heckeValue,
      ite_eq_right hq'.ne_one]

def modelsOfMetadata {N k : ℕ} [NeZero N] {b : BasisData} [NeZero b.fieldOrder]
    {χ : DirichletCharacter ℂ N} {target : Character} (hc : target.Presents χ)
    {tables : Tables} {p : ℕ+} (hk : 0 < k) (hw : b.weight = k)
    (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (laws : Metadata N k b.fieldOrder p tables target b.products) :
    ModelsColumns (k := k) χ b (tableCharacter tables) tables p hp := by
  classical
  let M (c : ProductColumn) (h : c ∈ b.products) :=
    realizeColumn hc laws.1 hk hp hs c (laws.2.2 c h) (laws.2.1 c h)
  refine ⟨fun c ↦ if h : c ∈ b.products then (M c h).val.val else 0, ?_, ?_, ?_⟩
  · intro c h
    rw [dite_eq_left h, hw]; exact (M c h).val.property
  · intro c h degree i
    rw [dite_eq_left h]
    exact (M c h).property 1 _ _ (Nat.le_of_lt_succ i.isLt)
  · intro c h i
    rw [dite_eq_left h, hecke_modular_coeff hk hp hs]
    exact (M c h).property p _ _ (Nat.le_of_lt_succ i.isLt)

end WeightTwoCusps.Eisenstein.CuspBasis.Search
