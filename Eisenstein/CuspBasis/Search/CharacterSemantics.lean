module

public import Eisenstein.CuspBasis.Search.Characters
public import Eisenstein.Tactic.ProductCoefficient
public import Dimension.Character.General
import all Eisenstein.CuspBasis.Search.Characters

/-! # Interpreting the native exponent arrays as complex Dirichlet characters -/

public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- An exponent table presenting the supplied character in the positive complex embedding.
Only values on units enter the definition. -/
structure Character.Presents (c : Character) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) : Prop where
  level : c.label.1 = N
  order_ne_zero : c.order ≠ 0
  reduced (u : (ZMod N)ˣ) : c.exponent (u : ZMod N).val < c.order
  value (u : (ZMod N)ˣ) : χ u = Complex.exp
    (2 * Real.pi * Complex.I * (c.exponent (u : ZMod N).val : ℂ) / c.order)

theorem Character.Presents.onUnits {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {c : Character} (h : c.Presents χ) (u : (ZMod N)ˣ) :
    letI : NeZero c.order := ⟨h.order_ne_zero⟩
    χ u = ZMod.stdAddChar (c.exponent (u : ZMod N).val : ZMod c.order) := by
  let _ : NeZero c.order := ⟨h.order_ne_zero⟩
  rw [h.value]
  have e := ZMod.stdAddChar_coe (N := c.order) (c.exponent (u : ZMod N).val : ℤ)
  simpa only [Int.cast_natCast] using e.symm

/-- The executable kernel used by `Search.dimension`. -/
def Character.Presents.kernel {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {c : Character} (h : c.Presents χ) : CharacterKernel χ where
  contains x := c.exponent x.val == 0
  mem_iff u := by
    let _ : NeZero c.order := ⟨h.order_ne_zero⟩
    rw [beq_iff_eq, h.onUnits u, stdAddChar_natCast, (stdAddChar_primitive _).pow_eq_one_iff_dvd]
    exact ⟨fun e ↦ e ▸ dvd_zero _, fun e ↦ Nat.eq_zero_of_dvd_of_lt e (h.reduced u)⟩

/-- A successful native dimension is the analytic dimension, including incompatible parity. -/
theorem dimension_eq_finrank {N k : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {c : Character} (hc : c.Presents χ) (hk : 2 ≤ k) :
    dimension k c = .ok (Module.finrank ℂ (cuspFormsWithCharacter k χ)) := by
  have hcN := hc.level
  subst N
  let D := Module.finrank ℂ (cuspFormsWithCharacter k χ)
  have h : CharacterDimension.formula k (fun x : ZMod c.label.1 ↦ c.exponent x.val == 0) =
      (D : ℚ) := (CharacterDimension.finrank_eq_formula hc.kernel k hk).symm
  simp [dimension, NeZero.ne c.label.1, (dimensionValue _ _).property, h, D]

end WeightTwoCusps.Eisenstein.CuspBasis.Search
