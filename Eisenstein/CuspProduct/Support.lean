module

public import Eisenstein.ModularForm
public import Mathlib.NumberTheory.Divisors

/-! # Finite tests for the denominators supporting an Eisenstein constant term -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein

open TauCeti.EisensteinSeries

variable {N k l : ℕ}

/-- Regard the same conductor pair and dilation at a common multiple of its level. -/
def indexAtLevel {M : ℕ} (N : ℕ) (a : CharIndex M k) (h : M ∣ N := by decide) :
    CharIndex N k :=
  { a with level_dvd := a.level_dvd.trans h }

/-- The denominator condition in the constant-term formula for a raised character pair. -/
abbrev AllowsDenominator (a : CharIndex N k) (d : ℕ) : Prop :=
  d.gcd a.t * a.v ∣ d ∧ (d / (d.gcd a.t * a.v)).Coprime a.u

/-- No divisor of the common level can support a nonzero constant term of both factors. -/
abbrev DisjointCuspSupports (a : CharIndex N k) (b : CharIndex N l) : Prop :=
  ∀ d ∈ N.divisors, ¬ (AllowsDenominator a d ∧ AllowsDenominator b d)

/-- A possible denominator descends to a divisor of the level. This includes
the representative of infinity, for which the original denominator is zero. -/
theorem allowsDenominator_gcd_level (a : CharIndex N k) {c : ℕ} (h : AllowsDenominator a c) :
    AllowsDenominator a (c.gcd N) := by
  have ht : a.t ∣ N := (dvd_mul_right a.t _).trans a.level_dvd
  have htv : a.t * a.v ∣ N :=
    (Nat.mul_dvd_mul_left a.t (dvd_mul_left a.v a.u)).trans a.level_dvd
  have hm : c.gcd a.t * a.v ∣ c.gcd N := Nat.dvd_gcd h.1
    ((Nat.mul_dvd_mul_right (Nat.gcd_dvd_right c a.t) a.v).trans htv)
  unfold AllowsDenominator
  rw [Nat.gcd_assoc, Nat.gcd_eq_right ht]
  exact ⟨hm, h.2.of_dvd_left (Nat.div_dvd_div hm (Nat.gcd_dvd_left c N))⟩

theorem DisjointCuspSupports.not_both [NeZero N] {a : CharIndex N k} {b : CharIndex N l}
    (h : DisjointCuspSupports a b) (c : ℕ) :
    ¬ (AllowsDenominator a c ∧ AllowsDenominator b c) := by
  rintro ⟨ha, hb⟩
  exact h (c.gcd N) (Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right c N, NeZero.ne N⟩)
    ⟨allowsDenominator_gcd_level a ha, allowsDenominator_gcd_level b hb⟩

end WeightTwoCusps.Eisenstein
