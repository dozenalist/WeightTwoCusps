module

public import Eisenstein.CuspBasis.Search.Selected
import all Eisenstein.CuspBasis.Search.Selected

/-! A basis indexed by the mathematical dimension, in the order fixed by the selector. -/

public noncomputable section
open Module UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N k a d : ℕ} {χ : DirichletCharacter ℂ N} {mode prefer : Bool}

/-- A checked success bit for a space is reusable at every Fourier precision.
The size comes from the mathematical dimension of the supplied character space. -/
theorem correctSelection_of_isOk [NeZero N] (hχ : IsConrey a χ)
    (success : (basis N k a mode prefer).isOk = true) :
    CorrectSelection N (k : ℤ) a χ mode prefer := by
  cases h : basis N k a mode prefer with
  | error e => simp [h, Except.isOk, Except.toBool] at success
  | ok b =>
    apply correctSelection_of_isBasis
    simpa only [selectedData, h, Except.toOption, Option.getD_some] using
      basis_ok_of_isConrey hχ h

theorem CorrectSelection.indexSize (h : CorrectSelection N (k : ℤ) a χ mode prefer)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = d) :
    (selectedData N k a mode prefer).coordinates.size = d := h.1.trans dim

/-- Reindex the selected family without evaluating its coordinates or Fourier coefficients. -/
def basisOfSelection (h : CorrectSelection N (k : ℤ) a χ mode prefer)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = d) :
    Basis (Fin d) ℂ (cuspFormsWithCharacter (k : ℤ) χ) :=
  h.2.choose.reindex (finCongr (h.indexSize dim))

theorem basisOfSelection_apply (h : CorrectSelection N (k : ℤ) a χ mode prefer)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = d) (j : Fin d) :
    ((basisOfSelection h dim j).val : ℍ → ℂ) =
      (selectedData N k a mode prefer).form (factorCharacters N a)
        (Fin.cast (h.indexSize dim).symm j) := by
  rw [basisOfSelection, Basis.reindex_apply]
  exact (h.2.choose_spec _).1

/-- Every requested inclusive Fourier window uses the same position in the executable row array. -/
theorem basisOfSelection_prefix (h : CorrectSelection N (k : ℤ) a χ mode prefer)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = d) (j : Fin d) (degree : ℕ) :
    first_coeffs (degree + 1) ((basisOfSelection h dim j).val : ℍ → ℂ) =
      selectedPrefix N k a (some degree) mode prefer j := by
  rw [basisOfSelection, Basis.reindex_apply]
  exact (h.2.choose_spec _).2 (some degree)

theorem basisOfSelection_first100 (h : CorrectSelection N (k : ℤ) a χ mode prefer)
    (dim : finrank ℂ (cuspFormsWithCharacter (k : ℤ) χ) = d) (j : Fin d) :
    first_coeffs 100 ((basisOfSelection h dim j).val : ℍ → ℂ) =
      selectedPrefix N k a (some 99) mode prefer j :=
  basisOfSelection_prefix h dim j 99

end WeightTwoCusps.Eisenstein.CuspBasis.Search
