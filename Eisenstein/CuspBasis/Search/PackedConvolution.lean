module

public import Eisenstein.CuspBasis.Search.Convolution
import WeightTwoCusps.EtaQuotient.QExpansion.PackedCertificates
import all Init.Data.Nat.Fold

/-! # Random access to signed Cauchy coefficients with one integer multiplication -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

open EtaQuotient

private def ones (b : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 1 + b * ones b n

private theorem ones_eq {b : ℤ} (hb : 1 < b) (n : ℕ) :
    (b ^ n - 1) / (b - 1) = ones b n := by
  have h : b ^ n - 1 = ones b n * (b - 1) := by
    induction n with
    | zero => simp [ones]
    | succ n ih => rw [pow_succ, ones]; linear_combination b * ih
  rw [h, Int.mul_ediv_cancel _ (by omega)]

/-- Adding the same bias to every requested digit makes lower digits carry-free,
including when the polynomial or its coefficients are negative. -/
private theorem readDigit (b : ℤ) (bound : ℕ) (hb : (2 * bound : ℕ) < b)
    (xs : List ℤ) (hnorm : tableNorm xs ≤ bound) (len n : ℕ) (hn : n < len) :
    (evaluateTable b xs + bound * ones b len) / b ^ n % b - bound = tableCoefficient xs n := by
  have head : (xs.headD 0).natAbs ≤ bound := by
    cases xs with
    | nil => simp
    | cons x xs => simp only [tableNorm, List.headD_cons] at *; omega
  have tail : tableNorm xs.tail ≤ bound := by
    cases xs with
    | nil => exact hnorm
    | cons x xs => simp only [tableNorm] at hnorm; dsimp; omega
  have range : 0 ≤ xs.headD 0 + bound ∧ xs.headD 0 + bound < b := by omega
  have eval : evaluateTable b xs = xs.headD 0 + b * evaluateTable b xs.tail := by
    cases xs <;> simp [evaluateTable]
  cases len with
  | zero => omega
  | succ len =>
    have step : evaluateTable b xs + bound * ones b (len+1) =
        xs.headD 0 + bound + b * (evaluateTable b xs.tail + bound * ones b len) := by
      rw [eval, ones]; ring
    cases n with
    | zero =>
      rw [step, pow_zero, Int.ediv_one, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt range.1 range.2, add_sub_cancel_right]
      cases xs <;> rfl
    | succ n =>
      rw [pow_succ', ← Int.ediv_ediv_of_nonneg (show 0 ≤ b by omega), step,
        Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt range.1 range.2, zero_add]
      exact (readDigit b bound hb xs.tail tail len n (by omega)).trans (by cases xs <;> rfl)

def packList (bits : ℕ) (xs : List ℤ) (len : ℕ) : ℤ :=
  if len < 32 then xs.foldr (fun x acc => x + (acc <<< bits)) (0 : ℤ) else
    let half := len / 2
    packList bits (xs.take half) half +
      (packList bits (xs.drop half) (len - half) <<< (bits * half))
termination_by len
decreasing_by all_goals omega

private theorem eval_append (b : ℤ) (xs ys : List ℤ) :
    evaluateTable b (xs ++ ys) = evaluateTable b xs + b ^ xs.length * evaluateTable b ys := by
  induction xs with
  | nil => simp [evaluateTable]
  | cons x xs ih =>
    simp only [List.cons_append, evaluateTable, ih, List.length_cons, pow_succ]
    ring

private theorem pack_eq (bits len : ℕ) (xs : List ℤ) (hl : xs.length = len) :
    packList bits xs len = evaluateTable (2 ^ bits) xs := by
  induction len using Nat.strong_induction_on generalizing xs with
  | h len ih =>
    rw [packList]
    split
    · have e (ys : List ℤ) : ys.foldr (fun (x acc : ℤ) => x + (acc <<< bits)) (0 : ℤ) =
            evaluateTable (2^bits) ys := by
        induction ys with
        | nil => rfl
        | cons y ys eq => rw [List.foldr_cons, eq, Int.shiftLeft_eq, mul_comm]; rfl
      exact e xs
    · dsimp only
      have half : len / 2 ≤ len := by omega
      have size : (xs.take (len/2)).length = len/2 := by simp [hl, half]
      rw [ih _ (by omega) _ size, ih _ (by omega) _ (by simp [hl]), Int.shiftLeft_eq, pow_mul,
        mul_comm (evaluateTable _ (xs.drop _))]
      simpa only [List.take_append_drop, size] using
        (eval_append (2 ^ bits) (xs.take (len/2)) (xs.drop (len/2))).symm

structure PackedChannel where
  length : Nat
  bits : Nat
  base : ℤ
  digits : ℤ
  bias : Nat
  denominator : Nat
  left : IntegerChannel
  right : IntegerChannel

/-- Structural Horner evaluation for kernel certificates, with the equivalent
divide-and-conquer packer used by the compiler. -/
def packDigits (bits : ℕ) (xs : List ℤ) : ℤ :=
  xs.foldr (fun x acc => x + (acc <<< bits)) 0

private theorem packDigits_eq (bits : ℕ) (xs : List ℤ) :
    packDigits bits xs = evaluateTable (2 ^ bits) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [packDigits, List.foldr_cons, evaluateTable, Int.shiftLeft_eq] at ih ⊢
    rw [ih, mul_comm]

def packDigitsFast (bits : ℕ) (xs : List ℤ) := packList bits xs xs.length

@[csimp] theorem packDigits_eq_fast : packDigits = packDigitsFast := by
  funext bits xs
  exact (packDigits_eq bits xs).trans (pack_eq bits _ xs rfl).symm

def PackedChannel.read (p : PackedChannel) (n : Nat) : ℚ :=
  if n < p.length then mkRat (((p.digits >>> (p.bits * n)) % p.base) - p.bias) p.denominator
  else channelDiagonal p.left p.right n

/-- Precompute the integer product. Each query reads a digit using a shift and a remainder. -/
def packedChannel (a b : IntegerChannel) (len : ℕ) :
    {p : PackedChannel // ∀ n, p.read n = channelDiagonal a b n} :=
  let bound := tableNorm a.numerators.toList * tableNorm b.numerators.toList
  let bits := (2 * bound + 1).log2 + 1
  let base := (1 : ℤ) <<< bits
  let mask := (((1 : ℤ) <<< (bits * len)) - 1) / (base - 1)
  let pack (v : Array ℤ) := packDigits bits v.toList
  let packed := pack a.numerators * pack b.numerators + bound * mask
  let den := a.denominator * b.denominator
  ⟨⟨len, bits, base, packed, bound, den, a, b⟩, by
    intro n
    unfold PackedChannel.read
    dsimp only
    split
    · rename_i hn
      unfold channelDiagonal
      apply congrArg (mkRat · den)
      let xs := multiplyTables a.numerators.toList b.numerators.toList
      have hbase : base = 2 ^ bits := by simp [base, Int.shiftLeft_eq]
      have big : (2 * bound + 1 : ℕ) < base := by
        rw [hbase]; exact_mod_cast (Nat.lt_log2_self (n := 2 * bound + 1))
      have mask_eq : mask = ones base len := by
        rw [← ones_eq (by omega)]
        simp [mask, hbase, Int.shiftLeft_eq, pow_mul]
      have hp : packed = evaluateTable base xs + bound * ones base len := by
        simp [packed, pack, mask_eq, hbase, xs, packDigits_eq, evaluateTable_multiplyTables]
      rw [Int.shiftRight_eq_div_pow, pow_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
        ← hbase, hp,
        readDigit base bound (by omega) xs (tableNorm_multiplyTables ..) len n hn,
        tableCoefficient_multiplyTables]
      have get (v : Array ℤ) (i : ℕ) : tableCoefficient v.toList i = v[i]! := by
        by_cases h : i < v.size <;> simp [tableCoefficient, h, getElem!_pos, getElem?_pos]
      unfold convolution
      simp only [get]
      generalize n + 1 = count
      induction count with
      | zero => simp
      | succ count ih => rw [Nat.fold_succ, Finset.sum_range_succ, ih]
    · rfl⟩

def readRows (n : ℕ) : List (List PackedChannel) → Poly
  | [] => []
  | row :: rows => Poly.add (row.map (·.read n)) (0 :: readRows n rows)

/-- Store prepared numbers as data so every diagonal uses the same integer products. -/
inductive ProductPlan where
  | direct (left right : List IntegerChannel)
  | packed (rows : List (List PackedChannel))

def ProductPlan.read (f : ValueField) (p : ProductPlan) (n : ℕ) : Poly :=
  match p with
  | .direct l r => productDiagonal f l r n
  | .packed rows => Poly.trim (Poly.reduce f.lower (readRows n rows))

/-- Short inputs use direct dot products. Both paths return identical power-basis coordinates. -/
def prepareProduct (f : ValueField) (left right : List IntegerChannel) (len : ℕ) :
    {p : ProductPlan // p.read f = productDiagonal f left right} :=
  if len < 64 then ⟨.direct left right, rfl⟩ else
    let row (a : IntegerChannel) := right.map fun b => (packedChannel a b len).val
    ⟨.packed (left.map row), funext fun n => by
      have spec (ls : List IntegerChannel) :
          readRows n (ls.map row) = integralDiagonal right n ls := by
        induction ls with
        | nil => rfl
        | cons a as ih =>
          simp only [List.map_cons, readRows, ih, row, List.map_map, Function.comp_def,
            (packedChannel a _ len).property, integralDiagonal]
      exact congrArg (fun p => Poly.trim (Poly.reduce f.lower p)) (spec left)⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
