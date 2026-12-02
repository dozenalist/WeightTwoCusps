module

public import Dimension.Character.Specializations
public import WeightTwoCusps.Basis.Basic

/-! # Bases in a fixed character eigenspace from selected Fourier coefficients -/

@[expose] public noncomputable section

open Module UpperHalfPlane

namespace WeightTwoCusps.Eisenstein

variable {N n : ℕ} [NeZero N] {k : ℤ} {χ : DirichletCharacter ℂ N}

omit [NeZero N] in
/-- The matrix used for eta-quotient bases also detects independence in a
diamond eigenspace. Its rows are the underlying cusp forms. -/
theorem characterCuspForms_independent (v : Fin n → cuspFormsWithCharacter k χ)
    (c : Fin n → ℕ) (hdet : (qExpansionMatrix 1 (fun i ↦ (v i).val) c).det ≠ 0) :
    LinearIndependent ℂ v :=
  LinearIndependent.of_comp (cuspFormsWithCharacter k χ).subtype
    (linearIndependent_of_qExpansionMatrix_det_ne_zero one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N) _ c hdet)

/-- A nonsingular coefficient minor and the dimension of the eigenspace
certify precisely the supplied cusp forms as a basis. -/
def characterCuspBasis (v : Fin n → cuspFormsWithCharacter k χ) (c : Fin n → ℕ)
    (hdim : finrank ℂ (cuspFormsWithCharacter k χ) = n)
    (hdet : (qExpansionMatrix 1 (fun i ↦ (v i).val) c).det ≠ 0) :
    Basis (Fin n) ℂ (cuspFormsWithCharacter k χ) :=
  basisOfLinearIndependentOfCardEqFinrank' v (characterCuspForms_independent v c hdet)
    (by simpa using hdim.symm)

@[simp] theorem characterCuspBasis_apply (v : Fin n → cuspFormsWithCharacter k χ)
    (c : Fin n → ℕ) (hdim hdet) (i : Fin n) :
    characterCuspBasis v c hdim hdet i = v i :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' ..) i

/-- Turn explicit functions into a basis once each has been identified with
a cusp form of the specified character. The certificate supplied by the
product search is a left inverse to the selected coefficient matrix, whose
columns are the functions and whose rows are the selected Fourier degrees. -/
def productBasisOfDualBound (v : Fin n → ℍ → ℂ) (rows : Fin n → ℕ)
    (dual : Matrix (Fin n) (Fin n) ℂ)
    (hmem : ∀ j, ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = v j)
    (hdual : ∀ i j, ∑ t, dual i t * (qExpansion 1 (v j)).coeff (rows t) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j)
    (hbound : finrank ℂ (cuspFormsWithCharacter k χ) ≤ n) :
    Basis (Fin n) ℂ (cuspFormsWithCharacter k χ) := by
  let f := fun j ↦ (hmem j).choose
  have hdet : (qExpansionMatrix 1 (fun j ↦ (f j).val) rows).det ≠ 0 := by
    rw [← Matrix.det_transpose]
    apply Matrix.det_ne_zero_of_left_inverse (B := dual)
    ext i j
    change (∑ t, dual i t * (qExpansion 1 ((f j).val : ℍ → ℂ)).coeff (rows t)) = _
    rw [(hmem j).choose_spec]
    exact hdual i j
  exact characterCuspBasis f rows (hbound.antisymm (by
    simpa using (characterCuspForms_independent f rows hdet).fintype_card_le_finrank)) hdet

@[simp] theorem productBasisOfDualBound_apply (v : Fin n → ℍ → ℂ) (rows : Fin n → ℕ)
    (dual : Matrix (Fin n) (Fin n) ℂ) (hmem hdual hbound) (j : Fin n) :
    ((productBasisOfDualBound (k := k) (χ := χ) v rows dual hmem hdual hbound j).val : ℍ → ℂ) =
      v j := by
  simpa only [productBasisOfDualBound, characterCuspBasis_apply] using (hmem j).choose_spec

/-- Specialization to an exact analytic dimension, as in the eta basis constructor. -/
def productBasisOfDual (v : Fin n → ℍ → ℂ) (rows : Fin n → ℕ)
    (dual : Matrix (Fin n) (Fin n) ℂ)
    (hmem : ∀ j, ∃ f : cuspFormsWithCharacter k χ, (f.val : ℍ → ℂ) = v j)
    (hdual : ∀ i j, ∑ t, dual i t * (qExpansion 1 (v j)).coeff (rows t) =
      (1 : Matrix (Fin n) (Fin n) ℂ) i j)
    (hdim : finrank ℂ (cuspFormsWithCharacter k χ) = n) :
    Basis (Fin n) ℂ (cuspFormsWithCharacter k χ) :=
  productBasisOfDualBound v rows dual hmem hdual hdim.le

@[simp] theorem productBasisOfDual_apply (v : Fin n → ℍ → ℂ) (rows : Fin n → ℕ)
    (dual : Matrix (Fin n) (Fin n) ℂ) (hmem hdual hdim) (j : Fin n) :
    ((productBasisOfDual (k := k) (χ := χ) v rows dual hmem hdual hdim j).val : ℍ → ℂ) =
      v j := by
  exact productBasisOfDualBound_apply v rows dual hmem hdual hdim.le j

/-- The empty basis when the analytic dimension is zero. -/
def emptyCuspBasis (hdim : finrank ℂ (cuspFormsWithCharacter k χ) = 0) :
    Basis (Fin 0) ℂ (cuspFormsWithCharacter k χ) :=
  characterCuspBasis Fin.elim0 Fin.elim0 hdim (by simp)

/-- Dimension at level one in any weight at least two, for any spelling
of its unique Dirichlet character. -/
theorem finrank_character_level_one (χ : DirichletCharacter ℂ 1) (w : ℕ) (hw : 2 ≤ w) :
    finrank ℂ (cuspFormsWithCharacter w χ) = CharacterDimension.levelOneCuspDim w := by
  obtain rfl := DirichletCharacter.level_one χ
  rw [CharacterDimension.finrank_eq_cuspDim_levelOne (CharacterKernel.trivial 1) w hw,
    CharacterDimension.cuspDim, CharacterDimension.formula_levelOne w hw, Nat.floor_natCast]

end WeightTwoCusps.Eisenstein

/-- Evaluate the arithmetic dimension or a level-one analytic dimension,
or use a dimension proof from the local context. -/
macro "eisenstein_dimension" : tactic =>
  `(tactic| first
    | assumption
    | exact (WeightTwoCusps.Eisenstein.finrank_character_level_one _ _ (by decide)).trans
        (by decide +kernel)
    | (unfold WeightTwoCusps.CharacterDimension.cuspDim; decide +kernel))

/-- Certify parity vanishing using a character value at `-1`, or evaluate the
right side of an analytic dimension formula supplied by the caller. -/
macro "eisenstein_dimension" " using " h:term : tactic =>
  `(tactic| first
    | (apply WeightTwoCusps.finrank_cuspFormsWithCharacter_of_parity
       rw [($h)]
       norm_num <;> done)
    | exact ($h).trans (by decide +kernel)
    | eisenstein_dimension)

/-- Assemble a basis from the displayed product functions, Fourier degrees,
and dual matrix. Membership, the dual identities and dimension may be
supplied as local hypotheses. Outstanding obligations stay as goals. -/
macro "eisenstein_basis " v:term "," rows:term "," dual:term : tactic =>
  `(tactic| first
    | (apply WeightTwoCusps.Eisenstein.productBasisOfDualBound $v $rows $dual
       all_goals assumption
       done)
    | (apply WeightTwoCusps.Eisenstein.productBasisOfDual $v $rows $dual
       all_goals first | assumption | eisenstein_dimension | skip))
