module

public import Eisenstein.CuspBasis.Search.Field
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.ProductBasisForm
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Detecting zero in the positive complex embedding of a reduced field element. -/

public noncomputable section
open Polynomial
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

private theorem eval_reverse (z : ℂ) (xs : Poly) :
    (TauCeti.Polynomial.ofCoeffList xs.reverse).eval₂ (algebraMap ℚ ℂ) z = Poly.evalAt z xs := by
  induction xs with
  | nil => simp [Poly.evalAt]
  | cons a xs ih =>
    rw [List.reverse_cons, TauCeti.Polynomial.ofCoeffList_concat, Polynomial.eval₂_add,
      Polynomial.eval₂_mul_X, Polynomial.eval₂_C, ih, Poly.AtRoot.val_cons]
    simp [add_comm, mul_comm]

private theorem trim_nil_of_coefficients (xs : Poly) (zero : ∀ n, xs.getD n 0 = 0) :
    Poly.trim xs = [] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have ha : a = 0 := zero 0
    have tail := ih (fun n => zero (n+1))
    simp [Poly.trim, ha, tail]

/-- A rational polynomial shorter than the cyclotomic relation vanishes at the
selected root exactly when trimming it gives the executable zero representation. -/
theorem ValueField.trim_eq_nil_iff {m : ℕ} [NeZero m] (xs : Poly)
    (short : xs.length ≤ (ofOrder m).lower.length) :
    Poly.trim xs = [] ↔ cyclotomicValue m xs = 0 := by
  constructor
  · intro h
    rw [← Poly.val_trim, h, Poly.val_nil]
  · intro h
    let z := ZMod.stdAddChar (1 : ZMod m)
    let p := TauCeti.Polynomial.ofCoeffList xs.reverse
    have zero : aeval z p = 0 := by
      simpa only [p, aeval_def, eval_reverse, z, Poly.evalAt, cyclotomicValue] using h
    have divides : Polynomial.cyclotomic m ℚ ∣ p := by
      rw [Polynomial.cyclotomic_eq_minpoly_rat (stdAddChar_primitive m) (NeZero.pos m)]
      exact minpoly.dvd ℚ z zero
    have length : (ofOrder m).lower.length = m.totient := by
      simp [ofOrder, TauCeti.length_cyclotomicCoeffs]
    have degree : p.degree < (Polynomial.cyclotomic m ℚ).degree := by
      have deg := TauCeti.Polynomial.degree_ofCoeffList_lt xs.reverse
      rw [List.length_reverse] at deg
      rw [Polynomial.degree_cyclotomic]
      exact lt_of_lt_of_le deg (by exact_mod_cast (short.trans_eq length))
    have hp : p = 0 := by
      by_contra hn
      exact (not_le_of_gt degree) (Polynomial.degree_le_of_dvd divides hn)
    apply trim_nil_of_coefficients
    intro n
    simpa [p] using congrArg (fun f : Polynomial ℚ => f.coeff n) hp

/-- On reduced power-basis entries the coordinate solver accepts precisely a
zero residual in the complex embedding. This tests every equation in the
truncated column, including the nonpivot degrees. -/
theorem solveColumn_isSome_iff {m : ℕ} [NeZero m] (rows : Echelon) (width : ℕ)
    (target : Column) :
    let f := ValueField.ofOrder m
    let r := (residual f rows (target ++ Array.replicate width [])).extract 0 target.size
    (∀ x ∈ r, Poly.trim x = x ∧ x.length ≤ f.lower.length) →
    ((solveColumn f rows width target).isSome = true ↔ ∀ x ∈ r, cyclotomicValue m x = 0) := by
  intro f r reduced
  change (if r.any (fun x => !x.isEmpty) then (none : Option Column) else some _).isSome = true ↔ _
  have vanishes : (∀ x ∈ r, x = []) ↔ ∀ x ∈ r, cyclotomicValue m x = 0 := by
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    have test := ValueField.trim_eq_nil_iff (m := m) x (reduced x hx).2
    rwa [(reduced x hx).1] at test
  rw [← vanishes]
  simp [Array.mem_iff_getElem]
  exact ⟨fun h x i hi e => e ▸ h i hi, fun h i hi => h _ i hi rfl⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
