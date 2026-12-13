module

public import Eisenstein.CuspBasis.Search.CyclotomicInverseComplete
public import Eisenstein.CuspBasis.Search.FullLevelComplete
public import Eisenstein.CuspBasis.Search.PrimitiveCoverage
public import Eisenstein.CuspBasis.Search.Principal
public import Eisenstein.CuspBasis.Search.TiersComplete
public import Eisenstein.CuspBasis.Search.CharacterCoverage
import all Eisenstein.CuspBasis.Search.CharacterCoverage
import all Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search

/-!
# Total correctness of the cusp basis search

For positive levels and valid Conrey labels the search succeeds in every weight at least
three. The selected expressions and all their Fourier windows are specified without reducing
the search in the kernel. The statements hold for either ordering and either translate flag.
-/

public noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N k a : ℕ} [NeZero N]

/-- The valid labels cover every character of a positive level. -/
theorem exists_isConrey (χ : DirichletCharacter ℂ N) : ∃ a, IsConrey a χ := by
  by_cases one : N = 1
  · subst N
    exact ⟨1, isConrey_levelOne χ⟩
  obtain ⟨f, hf⟩ := characterAt_exists N
  obtain ⟨a, ha, present⟩ := characterAt_surjective hf χ
  have bounds : (1 ≤ a ∧ a < 1 + N) ∧ a.gcd N = 1 := by simpa [characterLabels] using ha
  have check : (a == 0 || a > N || a.gcd N != 1) = false := by
    simp [bounds.2]
    omega
  refine ⟨a, Thunk.mk fun _ => (characterLabels N).map fun i =>
    if i == a then (f a).val else (f i).val, _, ?_, present⟩
  simp only [lookupTarget, characterCatalogue, one, false_and, ↓reduceIte,
    generalCharacterCatalogue, check, Bool.false_eq_true, hf, bind, Except.bind, pure, Except.pure]

/-- The executable returns its selected data, even when the requested space is empty. -/
theorem basis_eq_ok (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N) (cop : a.Coprime N)
    (mode prefer : Bool) :
    basis N k a mode prefer = .ok (selectedData N k a mode prefer) := by
  have success := basis_isOk_of_coverage hk ha bound cop mode prefer invertsPivots
    (basis_isOk_fullLevel hk (invertsPivots 1) mode prefer)
    (fun _ _ lookup hne => primitiveCatalogue_complete lookup hne)
  unfold selectedData
  cases e : basis N k a mode prefer with
  | ok => rfl
  | error => simp [e, Except.isOk, Except.toBool] at success

/-- The exact ordered output is a basis of the space with the requested character.
No evaluation of the selector is needed to apply this theorem. -/
theorem basis_ok (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N) (cop : a.Coprime N)
    (mode prefer : Bool) :
    (selectedData N k a mode prefer).IsBasis k (targetCharacter N a) (factorCharacters N a) :=
  basis_ok_of_run (basis_eq_ok hk ha bound cop mode prefer)

/-- Every expansion succeeds and gives the actual Fourier coefficients of that same basis,
at the Sturm bound by default and through any specified degree otherwise. -/
theorem basisWithExpansion_eq_ok (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N) (cop : a.Coprime N)
    (last : Option ℕ) (mode prefer : Bool) :
    let out := (selectedData N k a mode prefer, selectedRows N k a last mode prefer)
    basisWithExpansion N k a last mode prefer = .ok out ∧ ExpansionCorrect N k a last out := by
  obtain ⟨rows, run⟩ := basisWithExpansion_of_basis (last := last)
    (basis_eq_ok hk ha bound cop mode prefer)
  refine ⟨?_, basis_ok hk ha bound cop mode prefer, selectedRows_size, fun j => ?_⟩
  · simp only [selectedRows, run]
    rfl
  · exact selectedData_prefix last j

/-- The indexed basis, its dimension and its coefficients for an identified character. -/
theorem correctSelection {k : ℤ} (hk : 3 ≤ k)
    {χ : DirichletCharacter ℂ N} (hχ : IsConrey a χ) (mode prefer : Bool) :
    CorrectSelection N k a χ mode prefer := by
  obtain ⟨ha, bound, cop⟩ := hχ.valid
  obtain ⟨w, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k by omega)
  exact correctSelection_of_isBasis (basis_ok_of_isConrey hχ
    (basis_eq_ok (by exact_mod_cast hk : 3 ≤ w) ha bound cop mode prefer))

/-- A valid numeric label alone suffices to specify the dimension, forms and all prefixes. -/
theorem correctSelection_target {k : ℤ} (hk : 3 ≤ k) (ha : 0 < a) (bound : a ≤ N)
    (cop : a.Coprime N) (mode prefer : Bool) :
    CorrectSelection N k a (targetCharacter N a) mode prefer := by
  obtain ⟨_, _, lookup⟩ := characterCatalogue_exists ha bound cop
  exact correctSelection hk (isConrey_targetCharacter lookup) mode prefer

/-- For every character, a single label works at all weights and in all search modes. -/
theorem exists_correctSelection (χ : DirichletCharacter ℂ N) :
    ∃ a, IsConrey a χ ∧ ∀ k : ℤ, 3 ≤ k → ∀ mode prefer,
      CorrectSelection N k a χ mode prefer := by
  obtain ⟨a, hχ⟩ := exists_isConrey χ
  exact ⟨a, hχ, fun _ hk => correctSelection hk hχ⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
