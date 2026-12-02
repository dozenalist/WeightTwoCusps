module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Analysis.Complex.Basic

/-!
# Executable arithmetic for the Cohen–Oesterlé formula

For fixed level and weight the formula depends only on the character kernel.
The value at a cubic elliptic root is averaged with its inverse. This gives
the rational summand `1` or `-1/2`, even for characters of large order.
-/

@[expose] public section

namespace WeightTwoCusps

/-- A finite, decidable description of the kernel on units. Entries on nonunits
are irrelevant. Proof fields disappear when the evaluator is compiled. -/
structure CharacterKernel {N : ℕ} (χ : DirichletCharacter ℂ N) where
  contains : ZMod N → Bool
  mem_iff (u : (ZMod N)ˣ) : contains u = true ↔ χ u = 1

namespace CharacterKernel

/-- Every complex Dirichlet character admits kernel data. For evaluation, supply
a decidable table or a character with values in a finite group. -/
noncomputable def ofCharacter {N : ℕ} (χ : DirichletCharacter ℂ N) : CharacterKernel χ := by
  classical
  exact ⟨fun a ↦ decide (χ a = 1), fun _ ↦ decide_eq_true_iff⟩

/-- The principal character is trivial on every unit, including at level one. -/
def trivial (N : ℕ) : CharacterKernel (1 : DirichletCharacter ℂ N) where
  contains _ := true
  mem_iff u := by simp

/-- Compute the kernel before embedding the character values in the complex numbers.
For example, the image group may be roots of unity encoded by exponents. -/
def ofUnitHom {N : ℕ} [NeZero N] {G : Type*} [Group G] [DecidableEq G]
    (ρ : (ZMod N)ˣ →* G) (ι : G →* ℂˣ) (hi : Function.Injective ι) :
    CharacterKernel (MulChar.ofUnitHom (ι.comp ρ)) where
  contains a := if h : a.val.Coprime N then decide (ρ (ZMod.unitOfCoprime a.val h) = 1) else false
  mem_iff u := by
    have h := ZMod.val_coe_unit_coprime u
    have hu : ZMod.unitOfCoprime (u : ZMod N).val h = u := Units.ext (by simp)
    simp only [dite_eq_left h, hu, decide_eq_true_eq, MulChar.ofUnitHom_coe, MonoidHom.comp_apply]
    change ρ u = 1 ↔ ↑(ι (ρ u)) = (1 : ℂ)
    rw [← Units.val_one (α := ℂ), Units.val_inj, ← map_one ι, hi.eq_iff]

end CharacterKernel

namespace CharacterDimension

/-- Dedekind's psi function evaluated by a finite prime product. -/
def indexTerm (N : ℕ) : ℚ := N * ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))

def gammaFour (k : ℕ) : ℚ :=
  if k % 4 = 0 then 1/4 else if k % 4 = 2 then -1/4 else 0

def gammaThree (k : ℕ) : ℚ :=
  if k % 3 = 0 then 1/3 else if k % 3 = 2 then -1/3 else 0

variable {N : ℕ} [NeZero N]

/-- Triviality on the kernel of reduction modulo `d`. Testing the congruence
on natural representatives also covers `d = 1`. -/
def trivialOnReductionKernel (contains : ZMod N → Bool) (d : ℕ) : Bool :=
  decide (∀ u : (ZMod N)ˣ, (u : ZMod N).val % d = 1 % d → contains u = true)

/-- These are precisely the cusps contributing to Quer's `ν∞(χ)`. A cusp with
denominator `d` contributes when the character factors through `N / gcd(d,N/d)`. -/
def cuspTerm (contains : ZMod N → Bool) : ℕ :=
  ∑ d ∈ N.divisors, let g := d.gcd (N / d)
    if trivialOnReductionKernel contains (N / g) then g.totient else 0

/-- The order-two elliptic character sum when the character is even. -/
def ellipticTwo (contains : ZMod N → Bool) : ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + 1 = 0),
    if contains a then 1 else -1

/-- The order-three elliptic character sum, after pairing inverse roots. -/
def ellipticThree (contains : ZMod N → Bool) : ℚ :=
  ∑ a ∈ Finset.univ.filter (fun a : ZMod N ↦ a ^ 2 + a + 1 = 0),
    if contains a then 1 else -(1/2)

/-- Cohen–Oesterlé's arithmetic expression for positive level and `k ≥ 2`.
Wrong parity gives zero. The rational result retains all denominators. -/
def formula (k : ℕ) (contains : ZMod N → Bool) : ℚ :=
  if contains (-1) = decide (Even k) then
    (if k = 2 ∧ trivialOnReductionKernel contains 1 then 1 else 0) +
    ((k : ℚ) - 1) * indexTerm N / 12 +
    gammaFour k * ellipticTwo contains + gammaThree k * ellipticThree contains -
    cuspTerm contains / 2
  else 0

/-- Natural-number evaluation on the intended weight domain. The proof argument
excludes weight one, where the dimension has a different formula. -/
@[macro_inline] def cuspDim (k : ℕ) (_hk : 2 ≤ k) {χ : DirichletCharacter ℂ N}
    (K : CharacterKernel χ) : ℕ :=
  ⌊formula k K.contains⌋₊

end CharacterDimension
end WeightTwoCusps
