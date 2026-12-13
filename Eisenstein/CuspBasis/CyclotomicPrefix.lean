module

public import Eisenstein.CuspBasis.QuadraticPrefix
public import Eisenstein.CuspBasis.CyclotomicMatrix

/-! # Exact Fourier arithmetic in the common character field

The arithmetic data are rational coefficient lists in ascending order. Reduction uses
a checked monic relation at the *positive* primitive root, including when a factor
character has smaller order than the field used for the product coordinates.
-/

@[expose] public section

open UpperHalfPlane DirichletCharacter
namespace WeightTwoCusps.Eisenstein.CuspBasis

abbrev Poly := List ℚ

namespace Poly

def add : Poly → Poly → Poly
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x+y) :: add a b

def scale (s : ℚ) (p : Poly) : Poly :=
  if s = 0 then [] else p.map (s * ·)

def mul : Poly → Poly → Poly
  | [], _ => []
  | x :: a, b => add (scale x b) (0 :: mul a b)

def sum (f : ℕ → Poly) : ℕ → Poly
  | 0 => []
  | n+1 => add (sum f n) (f n)

def trim : Poly → Poly
  | [] => []
  | x :: xs => let ys := trim xs; if x = 0 ∧ ys = [] then [] else x :: ys

/-- Horner reduction modulo X^r - lower(X), where r = lower.length. -/
def reduce (lower : Poly) : Poly → Poly
  | [] => []
  | x :: xs =>
    let p := x :: reduce lower xs
    if p.length ≤ lower.length then p else
      add (p.take lower.length) (mul (p.drop lower.length) lower)

/-- Interpret power-basis coordinates in a chosen complex embedding. -/
noncomputable def evalAt (z : ℂ) (p : Poly) : ℂ :=
  p.foldr (fun c x ↦ (c : ℂ) + z * x) 0

namespace AtRoot
variable {z : ℂ}
local notation "val" => evalAt z

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (x : ℚ) (p : Poly) : val (x :: p) = (x : ℂ) + z * val p := rfl

theorem val_add (p q : Poly) : val (add p q) = val p + val q := by
  induction p generalizing q with
  | nil => simp [add]
  | cons x p ih => cases q <;> simp [add, ih] <;> ring

theorem val_scale (s : ℚ) (p : Poly) : val (scale s p) = s * val p := by
  by_cases hs : s = 0
  · simp [hs, scale]
  · simp only [scale, if_neg hs]
    induction p with
    | nil => simp
    | cons x p ih => simp only [List.map_cons, val_cons, Rat.cast_mul, ih]; ring

theorem val_mul (p q : Poly) : val (mul p q) = val p * val q := by
  induction p with
  | nil => simp [mul]
  | cons x p ih => simp only [mul, val_add, val_scale, val_cons, Rat.cast_zero, zero_add, ih]; ring

theorem val_trim (p : Poly) : val (trim p) = val p := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    simp only [trim]
    split
    · obtain ⟨rfl, h⟩ := ‹_ ∧ _›
      simp [val_cons, ← ih, h]
    · rw [val_cons, ih, val_cons]

private theorem val_split (p : Poly) (d : ℕ) :
    val p = val (p.take d) + z^d * val (p.drop d) := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    cases p with
    | nil => simp
    | cons x p =>
      simp only [List.take_succ_cons, List.drop_succ_cons, val_cons, pow_succ]
      rw [ih p]; ring

theorem val_reduce (lower : Poly) (hr : z^lower.length = val lower) (p : Poly) :
    val (reduce lower p) = val p := by
  induction p with
  | nil => rfl
  | cons x xs ih =>
    rw [reduce]
    split
    · simp only [val_cons, ih]
    · rw [val_add, val_mul, mul_comm (val _) (val lower), ← hr, ← val_split]
      simp only [val_cons, ih]

end AtRoot

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m
local notation "ζ" => ZMod.stdAddChar (1 : ZMod m)

@[simp] theorem val_nil : val [] = 0 := rfl

@[simp] theorem val_cons (x : ℚ) (p : Poly) : val (x :: p) = (x : ℂ) + ζ * val p := rfl

theorem val_add (p q : Poly) : val (add p q) = val p + val q :=
  AtRoot.val_add (z := ζ) p q

theorem val_scale (s : ℚ) (p : Poly) : val (scale s p) = s * val p :=
  AtRoot.val_scale (z := ζ) s p

theorem val_mul (p q : Poly) : val (mul p q) = val p * val q :=
  AtRoot.val_mul (z := ζ) p q

theorem val_sum (f : ℕ → Poly) (n : ℕ) : val (sum f n) = ∑ i ∈ Finset.range n, val (f i) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum, val_add, ih, Finset.sum_range_succ]

theorem val_shift (n : ℕ) (p : Poly) : val (List.replicate n 0 ++ p) = ζ ^ n * val p := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, pow_succ]; ring

theorem val_trim (p : Poly) : val (trim p) = val p :=
  AtRoot.val_trim (z := ζ) p

theorem val_reduce (lower : Poly) (hr : ζ^lower.length = val lower) (p : Poly) :
    val (reduce lower p) = val p :=
  AtRoot.val_reduce (z := ζ) lower hr p

end Poly

local notation "ζ" m => ZMod.stdAddChar (1 : ZMod m)

theorem root_stride (m r s : ℕ) [NeZero m] [NeZero r] (h : m = r*s) :
    (ζ m)^s = ζ r := by
  have he := GP.Coeffs.eval_expand_common r m s h [0,1]
  simpa [GP.Coeffs.eval_expand, GP.Coeffs.eval_cons, GP.Coeffs.eval_nil] using he

/-- The character at n as a monomial in the common field, with zero at nonunits. -/
def charPoly (N stride : ℕ) (exps : List ℕ) (n : ℕ) : Poly :=
  if n.Coprime N then List.replicate (stride * exps.getD (n % N) 0) 0 ++ [1] else []

theorem charPoly_table {N r m : ℕ} [NeZero N] [NeZero r] [NeZero m] (s : ℕ)
    (hs : m = r*s) (xs : List ℕ) (h₁ h₂) (n : ℕ) :
    CharacterKernel.characterOfExponents (exponentTableHom N r xs h₁ h₂) (n : ZMod N) =
      cyclotomicValue m (charPoly N s xs n) := by
  rw [characterOfExponents_apply_nat]
  simp only [residueExponent, stdAddChar_natCast, ZMod.val_natCast, charPoly]
  split <;> simp [Poly.val_shift, pow_mul, root_stride m r s hs]

theorem charPoly_principal (m N n : ℕ) [NeZero m] :
    (1 : DirichletCharacter ℂ N) (n : ZMod N) = cyclotomicValue m (charPoly N 0 [] n) := by
  rw [Tactic.principal_apply_nat]
  simp [charPoly, apply_ite]

structure CharData where
  level : ℕ
  stride : ℕ
  exps : List ℕ
  deriving Inhabited

def CharData.value (a : CharData) := charPoly a.level a.stride a.exps

def bernoulliPoly (a : CharData) (k : ℕ) : Poly :=
  Poly.scale ((a.level : ℚ) ^ ((k : ℤ) - 1)) <| Poly.sum (fun i ↦
    Poly.scale (Tactic.bernoulliEval k ((if i = 0 then a.level else i : ℕ) / (a.level : ℚ)))
      (a.value i)) a.level

def divisorPoly (a b : CharData) (e n : ℕ) : Poly :=
  Poly.sum (fun i ↦ if i+1 ∣ n then
    Poly.scale ((i+1 : ℕ) ^ e : ℕ) (Poly.mul (b.value (n/(i+1))) (a.value (i+1))) else []) n

def factorPoly (a b : CharData) (k t n : ℕ) : Poly :=
  if n = 0 then Poly.add
    (if b.level = 1 then Poly.scale (-1 / (2*k)) (bernoulliPoly a k) else [])
    (if k = 1 ∧ a.level = 1 then Poly.scale (-1/2) (bernoulliPoly b 1) else [])
  else if t ∣ n then divisorPoly a b (k-1) (n/t) else []

variable {m : ℕ} [NeZero m]
local notation "val" => cyclotomicValue m

private theorem bernoulliPoly_spec (a : CharData) [NeZero a.level] (χ : DirichletCharacter ℂ a.level)
    (h : ∀ n : ℕ, χ n = val (a.value n)) (k : ℕ) :
    χ.generalizedBernoulli k = val (bernoulliPoly a k) := by
  rw [Tactic.generalizedBernoulli_range, bernoulliPoly, Poly.val_scale, Poly.val_sum]
  simp [Poly.val_scale, Tactic.bernoulliEval_eq, h, eq_ratCast, mul_comm]

private theorem divisorPoly_spec (a b : CharData) [NeZero a.level] [NeZero b.level]
    (α : DirichletCharacter ℂ a.level) (β : DirichletCharacter ℂ b.level)
    (ha : ∀ n : ℕ, α n = val (a.value n)) (hb : ∀ n : ℕ, β n = val (b.value n)) (e n : ℕ) :
    twistedDivisorSum e β α n = val (divisorPoly a b e n) := by
  rw [twistedDivisorSum_apply, Nat.divisors, Finset.sum_filter, Finset.sum_Ico_eq_sum_range,
    divisorPoly, Poly.val_sum]
  have ha' (i : ℕ) : α ((i : ZMod a.level) + 1) = val (a.value (i+1)) := by simpa using ha (i+1)
  simp [Nat.add_comm, ha', hb, apply_ite, Poly.val_scale, Poly.val_mul, mul_comm, mul_left_comm]

theorem fourierCoeff_eq_factorPoly (a b : CharData) [NeZero a.level] [NeZero b.level]
    (k t : ℕ+) (α : DirichletCharacter ℂ a.level) (β : DirichletCharacter ℂ b.level)
    (ha : ∀ n : ℕ, α n = val (a.value n)) (hb : ∀ n : ℕ, β n = val (b.value n)) (n : ℕ) :
    fourierCoeff k β α t n = val (factorPoly a b k t n) := by
  simp only [fourierCoeff, constantTerm, factorPoly, Poly.val_add,
    bernoulliPoly_spec a α ha, bernoulliPoly_spec b β hb, divisorPoly_spec a b α β ha hb]
  split_ifs <;> simp only [Poly.val_add, Poly.val_scale, Poly.val_nil, Rat.cast_neg,
    Rat.cast_div, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] <;> ring

theorem factorPoly_spec (a b : CharData) [NeZero a.level] [NeZero b.level]
    (k t : ℕ+) (α : DirichletCharacter ℂ a.level) (β : DirichletCharacter ℂ b.level)
    (ha : ∀ n : ℕ, α n = val (a.value n)) (hb : ∀ n : ℕ, β n = val (b.value n))
    (hn : ¬ ((k : ℕ) = 2 ∧ a.level = 1 ∧ b.level = 1))
    (hp : β (-1) * α (-1) = (-1 : ℂ)^(k : ℕ)) (n : ℕ) :
    (qExpansion 1 (productFactor k α β t)).coeff n = val (factorPoly a b k t n) :=
  (qExpansion_productFactor_coeff _ _ _ _ hn hp n).trans
    (fourierCoeff_eq_factorPoly a b k t α β ha hb n)

end WeightTwoCusps.Eisenstein.CuspBasis
