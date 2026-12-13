module

public import Eisenstein.CuspBasis.Certificate

/-! Explicit entries and Fourier prefixes carried by a certified basis. -/

@[expose] public section
open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

def withVerifiedPrefix {p : ℕ} (f : ℍ → ℂ) (xs : List ℂ) (_ : first_coeffs p f = xs) := f

def basisWithEntries {N d : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N} (v : Fin d → ℍ → ℂ)
    (B : Module.Basis (Fin d) ℂ (cuspFormsWithCharacter k χ))
    (_h : ∀ j, ((B j).val : ℍ → ℂ) = v j) := B

theorem basisWithEntries_apply {N d : ℕ} {k : ℤ} {χ : DirichletCharacter ℂ N}
    (v : Fin d → ℍ → ℂ) (B h) (j) :
    ((basisWithEntries (χ := χ) (k := k) v B h j).val : ℍ → ℂ) = v j := h j

end WeightTwoCusps.Eisenstein.CuspBasis
