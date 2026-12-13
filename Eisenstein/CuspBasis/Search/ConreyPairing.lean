module

public import Eisenstein.CuspBasis.Search.TargetReduction
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.CharacterCoverage
import all Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Logarithms
import Init.Data.Nat.PowMod
import Init.Data.Range.Lemmas

/-!
# Identifying a named exponent table

The search uses hash tables to tabulate discrete logarithms. To compare one
named character with its Conrey label in the kernel, it suffices to check the
pairing on units. For this one comparison, use a finite list of powers.
-/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

@[expose] public section

/-- The exponent contributed by one cyclic factor in a common root order. -/
def localPhase (m q g : ℕ) (signed : Bool) (a x : ℕ) : ℕ :=
  let period := ((List.range' 1 q).find? (fun i => g ^ i % q == 1 % q)).getD 1
  let log (y : ℕ) :=
    let target := if signed && y % 4 == 3 then q - y % q else y
    ((List.range q).find? (fun i => g ^ i % q == target % q)).getD 0
  m / period * (log a * log x)

/-- The exponent of the Conrey pairing at one prime power. -/
def primePhase (m p e a x : ℕ) : ℕ :=
  if p = 2 then
    if 2 ≤ e then localPhase m 4 3 false a x +
      (if e = 2 then 0 else localPhase m (2 ^ e) 5 true a x)
    else 0
  else
    let phi := p * (p - 1)
    let g := ((List.range' 2 (p * p - 2)).find? fun g => decide (g.Coprime p) &&
      phi.primeFactorsList.eraseDups.all
        (fun l => Nat.powMod g (phi / l) (p * p) != 1)).getD 0
    localPhase m (p ^ e) g false a x

/-- The whole pairing as an exponent in a common root order. -/
def conreyPhase (N m a x : ℕ) : ℕ :=
  (N.primeFactorsList.eraseDups.map fun p => primePhase m p (N.factorization p) a x).sum

end

/-- A valid label determines one complex character, regardless of how it was presented. -/
public theorem IsConrey.eq {N a : ℕ} [NeZero N] {χ ψ : DirichletCharacter ℂ N}
    (hc : IsConrey a χ) (hd : IsConrey a ψ) : χ = ψ := by
  obtain ⟨_, _, left, hχ⟩ := hc
  obtain ⟨_, _, right, hψ⟩ := hd
  cases left.symm.trans right
  exact hχ.unique hψ

variable {N m q g e : ℕ}

private theorem find_period [NeZero q] (hg : g.Coprime q) :
    ((List.range' 1 q).find? (fun i => g ^ i % q == 1 % q)).getD 1 =
      orderOf (ZMod.unitOfCoprime g hg) := by
  let u := ZMod.unitOfCoprime g hg
  have test (i : ℕ) : (g ^ i % q == 1 % q) = true ↔ u ^ i = 1 := by
    rw [beq_iff_eq, ← ZMod.natCast_eq_natCast_iff', Nat.cast_pow, Nat.cast_one,
      Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime]
  have aux (k lo : ℕ) (pos : 0 < lo) (le : lo ≤ orderOf u) (hi : orderOf u < lo + k) :
      (List.range' lo k).find? (fun i => g ^ i % q == 1 % q) = some (orderOf u) := by
    induction k generalizing lo with
    | zero => omega
    | succ k ih =>
      rw [List.range'_succ]
      rcases le.eq_or_lt with rfl | lt
      · exact List.find?_cons_of_pos ((test _).mpr (pow_orderOf_eq_one u))
      · rw [List.find?_cons_of_neg (p := fun i => g ^ i % q == 1 % q) (a := lo) (fun h =>
          lt.not_ge (orderOf_le_of_pow_eq_one pos ((test _).mp h)))]
        exact ih (lo + 1) (by omega) lt (by omega)
  have bd : orderOf u ≤ Nat.card (ZMod q)ˣ := orderOf_le_card
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at bd
  rw [aux q 1 one_pos (orderOf_pos u) (by have := Nat.totient_le q; omega)]
  rfl

private theorem eval_local [NeZero N] [NeZero m] [NeZero q] (hd : q ∣ N)
    (hm : N.factorial ∣ m) (hg : g.Coprime q) (signed : Bool)
    (hs : signed = true → 4 ∣ q)
    (gen : ∀ y, y.Coprime q → ∃ i : ℕ, (g : ZMod q) ^ i = localLogRepresentative q signed y)
    {a x : ℕ} (ha : a.Coprime N) (hx : x.Coprime N) :
    ∃ t, localLog q g hg signed hs = .ok t ∧
      pairing [⟨q, hd, t⟩] a x = ZMod.stdAddChar (1 : ZMod m) ^ localPhase m q g signed a x := by
  obtain ⟨t, ok, ord, _, read⟩ := localLog_exists_of_generated hg signed hs gen
  refine ⟨t, ok, ?_⟩
  let c : Component N := ⟨q, hd, t⟩
  let : NeZero t.order := ⟨t.positive.ne'⟩
  have bd : t.order ≤ q := by
    have h : orderOf (ZMod.unitOfCoprime g hg) ≤ Nat.card (ZMod q)ˣ := orderOf_le_card
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] at h
    exact ord.le.trans (h.trans (Nat.totient_le q))
  have dvd : t.order ∣ m :=
    (Nat.dvd_factorial t.positive (bd.trans (Nat.le_of_dvd (NeZero.pos N) hd))).trans hm
  let target (y : ℕ) := if signed && y % 4 == 3 then q - y % q else y
  let log (y : ℕ) := ((List.range q).find? (fun i => g ^ i % q == target y % q)).getD 0
  have entry (y) (hy : Nat.Coprime y N) : coord c y ≡ log y [MOD t.order] := by
    have unit := hy.coprime_dvd_right hd
    have eq : (target y : ZMod q) = localLogRepresentative q signed y := by
      cases signed with
      | false => simp [target, localLogRepresentative]
      | true =>
        obtain ⟨i, hi⟩ := (unit.coprime_dvd_right (show 2 ∣ q from
          (by decide : 2 ∣ 4).trans (hs rfl))).odd_of_right
        have odd : y % 2 ≠ 0 := by omega
        simp only [target, Bool.true_and, beq_iff_eq, localLogRepresentative,
          ite_true, ZMod.χ₄_nat_eq_if_mod_four, ite_eq_right odd]
        rcases (show y % 4 = 1 ∨ y % 4 = 3 by omega) with h | h
        · simp [h]
        · simp [h, Nat.cast_sub (Nat.mod_lt y (NeZero.pos q)).le]
    let pass := fun i : ℕ => g ^ i % q == target y % q
    have test (i : ℕ) : pass i = true ↔ (g : ZMod q) ^ i = localLogRepresentative q signed y := by
      rw [← eq, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
      exact beq_iff_eq
    obtain ⟨lt, recover⟩ := read y
    have hit : ((List.range q).find? pass).isSome :=
      List.find?_isSome.mpr ⟨_, List.mem_range.mpr (lt.trans_le bd), (test _).mpr (recover unit)⟩
    have witness : pass (log y) = true := by
      change pass (((List.range q).find? pass).getD 0) = true
      cases run : (List.range q).find? pass with
      | none => simp [run] at hit
      | some z => exact List.find?_some run
    have readLog := localLog_entry_eq_mod hg signed hs gen ok unit ((test _).mp witness)
    change t.logs[y % q]! % t.order = log y % t.order
    rw [readLog, Nat.mod_mod]
  change root c ^ (coord c a * coord c x) * 1 = _
  rw [mul_one, localPhase, find_period hg, ← ord, pow_mul _ (m / t.order),
    root_stride m t.order _ (Nat.mul_div_cancel' dvd).symm]
  exact (root_pow c).mpr ((entry a ha).mul (entry x hx))

private theorem first_result {α : Type} (xs : List ℕ) (test : ℕ → Bool)
    (step : ℕ → Option α × Unit → Except String (ForInStep (Option α × Unit)))
    (skip : ∀ i, ¬test i = true → step i (none, ()) = .ok (.yield (none, ())))
    {g : ℕ} (first : xs.find? test = some g) {s : α}
    (got : step g (none, ()) = .ok (.done (some s, ()))) :
    forIn xs (none, ()) step = .ok (some s, ()) := by
  induction xs with
  | nil => cases first
  | cons i xs ih =>
    rw [List.forIn_cons]
    by_cases h : test i = true
    · rw [List.find?_cons_of_pos h] at first
      cases first
      rw [got]
      rfl
    · rw [List.find?_cons_of_neg h] at first
      rw [skip i h]
      exact ih first

variable [NeZero N] [NeZero m] {a x : ℕ}

private theorem eval_prime (hm : N.factorial ∣ m) (ha : a.Coprime N) (hx : x.Coprime N)
    {p : ℕ} (hp : p.Prime) (hd : p ^ e ∣ N) :
    ∃ cs, localLogs hp hd = .ok cs ∧
      pairing cs a x = ZMod.stdAddChar (1 : ZMod m) ^ primePhase m p e a x := by
  by_cases odd : p = 2
  · subst p
    unfold localLogs primePhase
    simp only [↓reduceDIte, ↓reduceIte]
    by_cases he : 2 ≤ e
    · have h4 : 4 ∣ 2 ^ e := pow_dvd_pow 2 he
      obtain ⟨s, hs, ev⟩ := eval_local (h4.trans hd) hm (by decide : Nat.Coprime 3 4)
        false (by simp) unsignedRepresentative_mod_four_is_three_power ha hx
      simp only [dite_eq_left he, ite_eq_left he, hs, bind, Except.bind, pure, Except.pure]
      by_cases h : e = 2
      · simp only [h, beq_self_eq_true, ite_true, add_zero]
        exact ⟨_, rfl, ev⟩
      · obtain ⟨five, hf, ev'⟩ := eval_local hd hm ((by decide : Nat.Coprime 5 2).pow_right _)
          true (fun _ => h4) (signedRepresentative_is_five_power he) ha hx
        simp only [beq_iff_eq, ite_eq_right h, hf, pow_add]
        refine ⟨_, rfl, ?_⟩
        rw [← ev, ← ev', ← pairing_append]
        rfl
    · simp [he, pairing, pure, Except.pure]
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let pass (g : ℕ) := (p * (p - 1)).primeFactorsList.eraseDups.all
    (fun l => Nat.powMod g (p * (p - 1) / l) (p * p) != 1)
  let test (g : ℕ) := decide (g.Coprime p) && pass g
  let step (g : ℕ) (_ : Option (List (Component N)) × Unit) :
      Except String (ForInStep (Option (List (Component N)) × Unit)) := do
    if hg : g.Coprime p then
      if pass g then
        let log ← localLog (p ^ e) g (hg.pow_right e) false (by simp)
        return .done (some [⟨p ^ e, hd, log⟩], ())
    return .yield (none, ())
  let xs := List.range' 2 (p * p - 2)
  have someG : (xs.find? test).isSome := by
    obtain ⟨g, lo, hi, hg, ok⟩ := conreyGenerator_exists hp odd
    exact List.find?_isSome.mpr ⟨g, by simp only [xs, List.mem_range'_1]; omega,
      by simpa only [test, decide_eq_true hg, Bool.true_and] using ok⟩
  obtain ⟨g, first⟩ := Option.isSome_iff_exists.mp someG
  have hit : test g = true := List.find?_some first
  obtain ⟨cop, ok⟩ : g.Coprime p ∧ pass g = true := by simpa [test] using hit
  have full := full_order_of_full_order_mod_prime_sq hp odd cop
    ((conreyGeneratorTest_iff hp cop).mp ok) e
  obtain ⟨log, eq, ev⟩ := eval_local hd hm (cop.pow_right _) false (by simp)
    (unsignedRepresentative_is_power_of_full_order _ full) ha hx
  have run : forIn xs (none, ()) step = .ok (some [⟨p ^ e, hd, log⟩], ()) := by
    apply first_result xs test step _ first
    · simp only [step, dite_eq_left cop, ok, ite_true, eq, bind, Except.bind, pure, Except.pure]
    · intro i hi
      by_cases h : i.Coprime p
      · have miss : ¬pass i = true := fun hit =>
          hi (by simp only [test, decide_eq_true h, hit, Bool.true_and])
        simp [step, miss, pure, Except.pure]
      · simp [step, h, pure, Except.pure]
  refine ⟨[⟨p ^ e, hd, log⟩], ?_, ?_⟩
  · unfold localLogs
    simp only [dite_eq_right odd, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
    dsimp only [xs, step, pass] at run
    rw [run]
    rfl
  · rw [primePhase, ite_eq_right odd]
    change _ = _ ^ localPhase m (p ^ e) ((xs.find? test).getD 0) false a x
    rw [first]
    exact ev

private theorem eval_list (hm : N.factorial ∣ m) (ha : a.Coprime N) (hx : x.Coprime N)
    (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) :
    ∃ cs : List (Component N),
      pairing cs a x = ZMod.stdAddChar (1 : ZMod m) ^
        (ps.map fun p => primePhase m p (N.factorization p) a x).sum ∧
      ∀ init, forIn' (m := Except String) ps init (fun p h acc => do
        let next ← localLogs (primes p h) (Nat.ordProj_dvd N p)
        return .yield (acc ++ next)) = .ok (init ++ cs) := by
  induction ps with
  | nil => exact ⟨[], by simp [pairing], by simp [pure, Except.pure]⟩
  | cons p ps ih =>
    have hp := primes p List.mem_cons_self
    obtain ⟨cs, ok, ev⟩ := eval_prime hm ha hx hp (Nat.ordProj_dvd N p)
    obtain ⟨ds, ev', loop⟩ := ih (fun q h => primes q (List.mem_cons_of_mem _ h))
    refine ⟨cs ++ ds, ?_, fun init => ?_⟩
    · rw [pairing_append, ev, ev', List.map_cons, List.sum_cons, pow_add]
    · rw [List.forIn'_cons]
      simp only [ok, bind, Except.bind, pure, Except.pure, ← List.append_assoc]
      exact loop _

private theorem eval_target (hm : N.factorial ∣ m) (ha : a.Coprime N) (hx : x.Coprime N)
    {χ : DirichletCharacter ℂ N} (present : IsConrey a χ) (hn : N ≠ 1) :
    χ (x : ZMod N) = ZMod.stdAddChar (1 : ZMod m) ^ conreyPhase N m a x := by
  let ps := N.primeFactorsList.eraseDups
  have primes (p : ℕ) (h : p ∈ ps) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_eraseDups.mp h)
  obtain ⟨cs, ev, loop⟩ := eval_list hm ha hx ps primes
  have h := loop []
  obtain ⟨ts, c, lookup, hc⟩ := present
  unfold lookupTarget characterCatalogue at lookup
  rw [ite_eq_right (fun h => hn h.1)] at lookup
  unfold generalCharacterCatalogue characterAt at lookup
  simp only [dite_eq_right (NeZero.ne N)] at lookup
  dsimp only [ps, primes] at h
  rw [h] at lookup
  split at lookup
  · cases lookup
  cases lookup
  exact (pairing_eq cs a hc hx).trans ev

/-- Check the character alone, independently of the weight and basis. The factorial
provides a common multiple of all the local periods. -/
public theorem isConrey_of_pairing {r : ℕ} [NeZero r] {xs : List ℕ} {hone hmul}
    (ha : 0 < a) (bound : a ≤ N) (cop : a.Coprime N)
    (check : ∀ i : Fin N, i.val.Coprime N →
      conreyPhase N (r * N.factorial) a i.val ≡ N.factorial * xs.getD i.val 0
        [MOD r * N.factorial]) :
    IsConrey a (CharacterKernel.characterOfExponents (exponentTableHom N r xs hone hmul)) := by
  have h := isConrey_validTarget ha bound cop
  suffices targetCharacter N a = CharacterKernel.characterOfExponents
      (exponentTableHom N r xs hone hmul) by rwa [← this]
  by_cases hn : N = 1
  · subst N
    exact Subsingleton.elim _ _
  let m := r * N.factorial
  let : NeZero m := ⟨Nat.mul_ne_zero (NeZero.ne r) (Nat.factorial_pos N).ne'⟩
  apply MulChar.ext
  intro u
  let i : Fin N := ⟨(u : ZMod N).val, ZMod.val_lt _⟩
  have unit := ZMod.val_coe_unit_coprime u
  have eval := eval_target (m := m) (dvd_mul_left _ _) cop unit h hn
  rw [ZMod.natCast_zmod_val] at eval
  rw [eval, characterOfExponents_apply_table, ite_eq_left unit,
    ← root_stride m r N.factorial rfl, ← pow_mul]
  have fin := orderOf_pos_iff.mp (show 0 < orderOf (ZMod.stdAddChar (1 : ZMod m)) by
    rw [← (stdAddChar_primitive m).eq_orderOf]
    exact NeZero.pos m)
  rw [fin.pow_eq_pow_iff_modEq, ← (stdAddChar_primitive m).eq_orderOf]
  exact check i unit

end WeightTwoCusps.Eisenstein.CuspBasis.Search
