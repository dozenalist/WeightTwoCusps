module

public import Eisenstein.Tactic.ProductCoefficient
public meta import Lean.Elab.Term

/-! # Checking GP matrix identities in a common cyclotomic embedding

Entries and quotient witnesses are ascending integer coefficient lists.
Each matrix product is checked over ℤ[X] up to a multiple of a polynomial
which has separately been verified to vanish at the chosen primitive root.
-/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.GP

abbrev Coeffs := List ℤ

namespace Coeffs

def eval (z : ℂ) (a : Coeffs) : ℂ := a.foldr (fun c s ↦ (c : ℂ) + z*s) 0

def add : Coeffs → Coeffs → Coeffs
  | [], b => b
  | a, [] => a
  | a :: as, b :: bs => (a+b) :: add as bs

def scale (c : ℤ) (a : Coeffs) : Coeffs := a.map (c * ·)

def mul : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: as, b =>
    if a = 0 then 0 :: mul as b else add (scale a b) (0 :: mul as b)

/-- Remove trailing zero coefficients before checking polynomial equality. -/
def trim : Coeffs → Coeffs
  | [] => []
  | a :: as =>
    let t := trim as
    if a = 0 ∧ t = [] then [] else a :: t

@[simp] theorem eval_cons (z : ℂ) (a : ℤ) (as : Coeffs) :
    eval z (a :: as) = (a : ℂ) + z * eval z as := rfl

@[simp] theorem eval_nil (z : ℂ) : eval z [] = 0 := rfl

private theorem eval_add (z : ℂ) (a b : Coeffs) : eval z (add a b) = eval z a + eval z b := by
  induction a generalizing b with
  | nil => simp [add, eval_nil]
  | cons a as ih =>
    cases b with
    | nil => simp [add, eval_nil]
    | cons b bs => rw [add, eval_cons, eval_cons, eval_cons, ih, Int.cast_add]; ring

private theorem eval_scale (z : ℂ) (c : ℤ) (a : Coeffs) : eval z (scale c a) = c * eval z a := by
  induction a with
  | nil => simp [scale, eval_nil]
  | cons a as ih =>
    change eval z ((c * a) :: scale c as) = _
    rw [eval_cons, eval_cons, ih, Int.cast_mul]; ring

private theorem eval_mul (z : ℂ) (a b : Coeffs) : eval z (mul a b) = eval z a * eval z b := by
  induction a with
  | nil => simp [mul, eval_nil]
  | cons a as ih =>
    rw [mul]
    split <;> simp_all only [eval_add, eval_scale, eval_cons, Int.cast_zero, zero_add] <;> ring

private theorem eval_trim (z : ℂ) (a : Coeffs) : eval z (trim a) = eval z a := by
  induction a with
  | nil => rfl
  | cons a as ih =>
    rw [trim]
    split <;> rename_i h
    · rw [eval_cons, ← ih, h.1, h.2, eval_nil, Int.cast_zero, mul_zero, add_zero]
    · rw [eval_cons, eval_cons, ih]

def factorProduct : List ℕ → Coeffs
  | [] => [1]
  | d :: ds =>
    let p := factorProduct ds
    add (List.replicate d 0 ++ p) (scale (-1) p)

private theorem eval_shift (z : ℂ) (d : ℕ) (p : Coeffs) :
    eval z (List.replicate d 0 ++ p) = z ^ d * eval z p := by
  induction d with
  | zero => simp
  | succ d ih => simp only [List.replicate_succ, List.cons_append, eval_cons, Int.cast_zero,
      zero_add, ih, pow_succ]; ring

/-- Substitute X^s for X when embedding the smaller PARI value field. -/
def expand (s : ℕ) : Coeffs → Coeffs
  | [] => []
  | a :: as => if as = [] then [a] else add [a] (List.replicate s 0 ++ expand s as)

theorem eval_expand (z : ℂ) (s : ℕ) (p : Coeffs) : eval z (expand s p) = eval (z^s) p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    rw [expand]
    split <;> simp_all only [eval_add, eval_cons, eval_nil, eval_shift, mul_zero, add_zero]

/-- Raising the larger positive root to the field-index power gives the
positive root in the smaller embedding. This fixes the choice of conjugate. -/
theorem eval_expand_common (m M s : ℕ) [NeZero m] [NeZero M] (h : M = m*s) (p : Coeffs) :
    eval (ZMod.stdAddChar (1 : ZMod M)) (expand s p) = eval (ZMod.stdAddChar (1 : ZMod m)) p := by
  rw [eval_expand, ← stdAddChar_natCast]
  have hs := ZMod.stdAddChar_coe (N := M) (s : ℤ)
  have hm := ZMod.stdAddChar_coe (N := m) 1
  simp only [Int.cast_one, Int.cast_natCast, mul_one] at hs hm
  change eval _ p = eval (ZMod.stdAddChar (1 : ZMod m)) p
  rw [hs, hm]
  congr 2
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hm0, hM0]
  rw [h, Nat.cast_mul]
  ring

private theorem eval_factorProduct (z : ℂ) (ds : List ℕ) :
    eval z (factorProduct ds) = (ds.map (fun d ↦ z^d - 1)).prod := by
  induction ds with
  | nil => norm_num [factorProduct, eval_cons, eval_nil]
  | cons d ds ih =>
    simp only [factorProduct, eval_add, eval_shift, eval_scale, Int.cast_neg, Int.cast_one,
      List.map_cons, List.prod_cons, ih]
    ring

/-- A polynomial relation certified with factors X^d−1. The denominator
factors have positive exponents below the order of the primitive root. -/
theorem root_relation (m : ℕ) [NeZero m] (p : Coeffs) (num den : List ℕ)
    (hd : ∀ d ∈ den, d ≠ 0 ∧ d < m)
    (h : trim (mul p (factorProduct den)) = trim (factorProduct (m :: num))) :
    eval (ZMod.stdAddChar (1 : ZMod m)) p = 0 := by
  let z := ZMod.stdAddChar (1 : ZMod m)
  have hz := stdAddChar_primitive m
  have he := congrArg (eval z) h
  simp only [eval_trim, eval_mul, eval_factorProduct, List.map_cons, List.prod_cons,
    z, hz.pow_eq_one, sub_self, zero_mul] at he
  refine (mul_eq_zero.mp he).resolve_right ?_
  apply List.prod_ne_zero
  simp only [List.mem_map, not_exists, not_and]
  intro d hmem
  exact sub_ne_zero.mpr (hz.pow_ne_one_of_pos_of_lt (hd d hmem).1 (hd d hmem).2)

def dot {r s t : ℕ} (a : Matrix (Fin r) (Fin s) Coeffs)
    (b : Matrix (Fin s) (Fin t) Coeffs) (i : Fin r) (j : Fin t) : Coeffs :=
  (List.ofFn fun k ↦ mul (a i k) (b k j)).foldr add []

noncomputable def values {r s : ℕ} (z : ℂ) (den : ℕ) (a : Matrix (Fin r) (Fin s) Coeffs) :
    Matrix (Fin r) (Fin s) ℂ := fun i j ↦ eval z (a i j) / den

private theorem eval_sum (z : ℂ) (xs : List Coeffs) :
    eval z (xs.foldr add []) = (xs.map (eval z)).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.foldr_cons, eval_add, ih, List.map_cons, List.sum_cons]

/-- Check one quotient polynomial for each entry of the matrix product. -/
theorem checkedMul {r s t : ℕ} (z : ℂ) (p : Coeffs) (hp : eval z p = 0)
    (da db dc : ℕ) [NeZero da] [NeZero db] [NeZero dc]
    (a : Matrix (Fin r) (Fin s) Coeffs) (b : Matrix (Fin s) (Fin t) Coeffs)
    (c quotient : Matrix (Fin r) (Fin t) Coeffs)
    (h : ∀ i j, trim (scale dc (dot a b i j)) =
      trim (add (scale (da*db : ℕ) (c i j)) (mul p (quotient i j)))) :
    values z da a * values z db b = values z dc c := by
  ext i j
  have he := congrArg (eval z) (h i j)
  simp only [eval_trim, eval_scale, dot, eval_sum, List.map_ofFn, Function.comp_def, eval_mul,
    eval_add, hp, zero_mul, add_zero, Fin.sum_ofFn, Int.cast_natCast, Nat.cast_mul, Int.cast_mul] at he
  simp only [Matrix.mul_apply, values, div_mul_div_comm, ← Finset.sum_div]
  apply (div_eq_div_iff (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne da))
    (Nat.cast_ne_zero.mpr (NeZero.ne db))) (Nat.cast_ne_zero.mpr (NeZero.ne dc))).mpr
  linear_combination he

def zeros (r s : ℕ) : Matrix (Fin r) (Fin s) Coeffs := fun _ _ ↦ []
def identity (d : ℕ) : Matrix (Fin d) (Fin d) Coeffs := fun i j ↦ if i = j then [1] else []

@[simp] theorem values_zeros (r s : ℕ) (z : ℂ) : values z 1 (zeros r s) = 0 := by
  ext; simp [values, zeros, eval_nil]

@[simp] theorem values_identity (d : ℕ) (z : ℂ) : values z 1 (identity d) = 1 := by
  ext i j
  simp only [values, identity, Matrix.one_apply]
  split <;> simp [eval_cons, eval_nil]

end Coeffs
end WeightTwoCusps.Eisenstein.GP

end

public meta section
open Lean Elab Term

/-- Construct a long integer coefficient list directly from decimal literals. -/
elab "gpPoly% " data:str : term => do
  let coeffs ← (data.getString.splitOn " ").mapM fun s ↦ do
    let some a := s.toInt? | throwErrorAt data "invalid integer coefficient {s}"
    return a
  return toExpr coeffs
