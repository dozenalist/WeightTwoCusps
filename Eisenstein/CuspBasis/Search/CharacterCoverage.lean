module

public import Eisenstein.CuspBasis.Search.LocalLogCoverage
public import Eisenstein.CuspBasis.Search.LabelSemantics
public import Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.LocalLogCoverage
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

/-!
# Nondegeneracy of the executable Conrey pairing

Each cyclic coordinate can be tested by a unit that is trivial in the other
coordinates. The Chinese remainder theorem combines these tests over prime
powers. Thus distinct Conrey labels give distinct characters, and the order
computed as a least common multiple is the actual character order.
-/

noncomputable section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {n q r : ℕ}

private def coord (c : Component n) (a : ℕ) : ℕ := c.log.logs[a % c.modulus]!

private def root (c : Component n) : ℂ :=
  letI : NeZero c.log.order := ⟨c.log.positive.ne'⟩
  ZMod.stdAddChar (1 : ZMod c.log.order)

private theorem root_order (c : Component n) : orderOf (root c) = c.log.order := by
  let : NeZero c.log.order := ⟨c.log.positive.ne'⟩
  exact (stdAddChar_primitive _).eq_orderOf.symm

private theorem root_pow (c : Component n) {a b : ℕ} :
    root c ^ a = root c ^ b ↔ a ≡ b [MOD c.log.order] := by
  rw [← root_order]
  exact (orderOf_pos_iff.mp (by rw [root_order]; exact c.log.positive)).pow_eq_pow_iff_modEq

private def pairing (cs : List (Component n)) (a x : ℕ) : ℂ :=
  (cs.map fun c => root c ^ (coord c a * coord c x)).prod

private theorem pairing_append (cs ds : List (Component n)) (a x : ℕ) :
    pairing (cs ++ ds) a x = pairing cs a x * pairing ds a x := by
  simp [pairing]

private theorem pairing_one (cs : List (Component n)) (a : ℕ) : pairing cs a 1 = 1 := by
  simp [pairing, coord, LocalLog.one]

private theorem pairing_congr {cs : List (Component n)} (levels : ∀ c ∈ cs, c.modulus ∣ q)
    {x y : ℕ} (e : x ≡ y [MOD q]) (a : ℕ) : pairing cs a x = pairing cs a y := by
  unfold pairing
  congr 1
  apply List.map_congr_left
  intro c hc
  have h : x % c.modulus = y % c.modulus := e.of_dvd (levels c hc)
  simp only [coord, h]

/-- Local coordinates distinguish units, and each coordinate can be read off
by pairing with a suitable unit. -/
private structure Complete (q : ℕ) (cs : List (Component n)) : Prop where
  levels : ∀ c ∈ cs, c.modulus ∣ q
  separates : ∀ a b : ℕ, a.Coprime q → b.Coprime q →
    (∀ c ∈ cs, coord c a ≡ coord c b [MOD c.log.order]) → a ≡ b [MOD q]
  test : ∀ c ∈ cs, ∃ x, x.Coprime q ∧ ∀ a, pairing cs a x = root c ^ coord c a

private theorem Complete.append {cs ds : List (Component n)} (hc : Complete q cs)
    (hd : Complete r ds) (cop : q.Coprime r) : Complete (q * r) (cs ++ ds) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c h
    rcases List.mem_append.mp h with h | h
    · exact (hc.levels c h).trans (dvd_mul_right ..)
    · exact (hd.levels c h).trans (dvd_mul_left ..)
  · intro a b ha hb he
    obtain ⟨ha, h'a⟩ := Nat.coprime_mul_iff_right.mp ha
    obtain ⟨hb, h'b⟩ := Nat.coprime_mul_iff_right.mp hb
    exact (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
      ⟨hc.separates a b ha hb fun c h => he c (List.mem_append_left _ h),
        hd.separates a b h'a h'b fun c h => he c (List.mem_append_right _ h)⟩
  · intro c h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, eval⟩ := hc.test c h
      obtain ⟨y, left, right⟩ := Nat.chineseRemainder cop x 1
      refine ⟨y, Nat.coprime_mul_iff_right.mpr
        ⟨left.gcd_eq.trans hx, right.gcd_eq.trans (by simp)⟩, fun a => ?_⟩
      rw [pairing_append, pairing_congr hc.levels left, pairing_congr hd.levels right, eval,
        pairing_one, mul_one]
    · obtain ⟨x, hx, eval⟩ := hd.test c h
      obtain ⟨y, left, right⟩ := Nat.chineseRemainder cop 1 x
      refine ⟨y, Nat.coprime_mul_iff_right.mpr
        ⟨left.gcd_eq.trans (by simp), right.gcd_eq.trans hx⟩, fun a => ?_⟩
      rw [pairing_append, pairing_congr hc.levels left, pairing_congr hd.levels right,
        eval, pairing_one, one_mul]

private theorem log_separates [NeZero q] {g : ℕ} (hg : g.Coprime q) (s : Bool)
    (hs : s = true → 4 ∣ q)
    (generated : ∀ x, x.Coprime q → ∃ i : ℕ, (g : ZMod q) ^ i = localLogRepresentative q s x)
    {log : LocalLog q} (run : localLog q g hg s hs = .ok log) {a b : ℕ}
    (ha : a.Coprime q) (hb : b.Coprime q)
    (eq : log.logs[a % q]! ≡ log.logs[b % q]! [MOD log.order]) :
    localLogRepresentative q s a = localLogRepresentative q s b := by
  obtain ⟨out, ok, ord, _, read⟩ := localLog_exists_of_generated hg s hs generated
  cases ok.symm.trans run
  rw [← (read a).2 ha, ← (read b).2 hb]
  rw [ord] at eq
  simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] using
    congrArg Units.val (pow_eq_pow_iff_modEq.mpr eq)

private theorem complete_single [NeZero q] {g : ℕ} (hg : g.Coprime q)
    (generated : ∀ x, x.Coprime q → ∃ i : ℕ, (g : ZMod q) ^ i = localLogRepresentative q false x)
    {log : LocalLog q} (run : localLog q g hg false (by simp) = .ok log) (hd : q ∣ n) :
    Complete q [⟨q, hd, log⟩] := by
  let c : Component n := ⟨q, hd, log⟩
  refine ⟨by simp, fun a b ha hb he => ?_, ?_⟩
  · exact (ZMod.natCast_eq_natCast_iff a b q).mp
      (log_separates hg false (by simp) generated run ha hb (he c (by simp [c])))
  · intro t ht
    have eq : t = c := List.mem_singleton.mp ht
    subst t
    refine ⟨g, hg, fun a => ?_⟩
    change (root c ^ (coord c a * coord c g)) * 1 = _
    rw [mul_one, root_pow]
    have one : coord c g ≡ 1 [MOD c.log.order] := by
      have h := localLog_entry_eq_mod hg false (by simp) generated run hg
        (i := 1) (by simp [localLogRepresentative])
      exact (show log.logs[g % q]! % log.order = 1 % log.order by rw [h, Nat.mod_mod])
    simpa using one.mul_left (coord c a)

private theorem complete_two_pair {e : ℕ} (he : 2 ≤ e) (hd : 2 ^ e ∣ n)
    {sign : LocalLog 4} {five : LocalLog (2 ^ e)}
    (hs : localLog 4 3 (by decide) false (by simp) = .ok sign)
    (hf : localLog (2 ^ e) 5 ((by decide : Nat.Coprime 5 2).pow_right _) true
      (fun _ => pow_dvd_pow 2 he) = .ok five) :
    Complete (2 ^ e)
      [⟨4, (show 4 ∣ 2 ^ e from pow_dvd_pow 2 he).trans hd, sign⟩, ⟨_, hd, five⟩] := by
  have h4 : 4 ∣ 2 ^ e := pow_dvd_pow 2 he
  let c : Component n := ⟨4, h4.trans hd, sign⟩
  let d : Component n := ⟨_, hd, five⟩
  have signLog := unsignedRepresentative_mod_four_is_three_power
  have fiveLog := signedRepresentative_is_five_power he
  have cop : Nat.Coprime 5 (2 ^ e) := (by decide : Nat.Coprime 5 2).pow_right _
  have neg {x : ℕ} (hx : x.Coprime (2 ^ e)) : x % 2 ≠ 0 := by
    rw [Nat.odd_iff.mp (hx.coprime_dvd_right (dvd_pow_self 2 (by omega))).odd_of_right]
    decide
  refine ⟨by simp [h4], fun a b ha hb heq => ?_, ?_⟩
  · have eq : (a : ZMod 4) = b :=
      log_separates (by decide : Nat.Coprime 3 4) false (by simp) signLog hs
        (ha.coprime_dvd_right h4) (hb.coprime_dvd_right h4) (heq c (by simp [c]))
    have eq' := log_separates cop true (fun _ => h4) fiveLog hf ha hb (heq d (by simp [d]))
    apply (ZMod.natCast_eq_natCast_iff a b _).mp
    simp only [localLogRepresentative, ite_true, eq, ZMod.χ₄_nat_eq_if_mod_four,
      ite_eq_right (neg hb)] at eq'
    split at eq' <;> simpa using eq'
  · intro t ht
    change t ∈ [c, d] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · let x := 2 ^ e - 1
      have plus : x + 1 = 2 ^ e := Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))
      have minus : (x : ZMod (2 ^ e)) = -1 := by
        apply eq_neg_of_add_eq_zero_left
        rw [← Nat.cast_one, ← Nat.cast_add, plus, ZMod.natCast_self]
      have hx : x.Coprime (2 ^ e) := (ZMod.isUnit_iff_coprime ..).mp (by simp [minus])
      have residue : x % 4 = 3 := by have := Nat.mod_eq_zero_of_dvd h4; omega
      have s1 : coord c x ≡ 1 [MOD c.log.order] := by
        have h := localLog_entry_eq_mod (by decide : Nat.Coprime 3 4) false (by simp)
          signLog hs (hx.coprime_dvd_right h4) (i := 1) (by
            have := (ZMod.natCast_eq_natCast_iff 3 x 4).mpr residue.symm
            simpa [localLogRepresentative] using this)
        exact (show sign.logs[x % 4]! % sign.order = 1 % sign.order by rw [h, Nat.mod_mod])
      have f0 : coord d x = 0 := by
        have h := localLog_entry_eq_mod cop true (fun _ => h4) fiveLog hf hx (i := 0)
          (by
            simp only [localLogRepresentative, ite_true, ZMod.χ₄_nat_eq_if_mod_four, residue]
            simp [neg hx, minus])
        simpa [coord, d] using h
      refine ⟨x, hx, fun a => ?_⟩
      change pairing [c, d] a x = root c ^ coord c a
      simp only [pairing, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, f0,
        mul_zero, pow_zero, mul_one, root_pow]
      simpa using s1.mul_left (coord c a)
    · have f1 : coord d 5 ≡ 1 [MOD d.log.order] := by
        have h := localLog_entry_eq_mod cop true (fun _ => h4) fiveLog hf cop (i := 1)
          (by norm_num [localLogRepresentative, ZMod.χ₄_nat_eq_if_mod_four])
        exact (show five.logs[5 % (2 ^ e)]! % five.order = 1 % five.order by rw [h, Nat.mod_mod])
      have s0 : coord c 5 = 0 := by
        change sign.logs[5 % 4]! = 0
        rw [show 5 % 4 = 1 % 4 by decide]
        exact sign.one
      refine ⟨5, cop, fun a => ?_⟩
      change pairing [c, d] a 5 = root d ^ coord d a
      simp only [pairing, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, s0,
        mul_zero, pow_zero, mul_one, one_mul, root_pow]
      simpa using f1.mul_left (coord d a)

private theorem complete_two {e : ℕ} (hd : 2 ^ e ∣ n) :
    ∃ cs, localLogs Nat.prime_two hd = .ok cs ∧ Complete (2 ^ e) cs := by
  unfold localLogs
  simp only [↓reduceDIte]
  by_cases he : 2 ≤ e
  · obtain ⟨s, hs, _⟩ := localLog_exists_of_generated (q := 4) (g := 3)
      (by decide) false (by simp) unsignedRepresentative_mod_four_is_three_power
    simp only [dite_eq_left he, hs, bind, Except.bind, pure, Except.pure]
    by_cases h : e = 2
    · subst e
      exact ⟨_, rfl, complete_single (by decide : Nat.Coprime 3 4)
        unsignedRepresentative_mod_four_is_three_power hs hd⟩
    · have h4 : 4 ∣ 2 ^ e := pow_dvd_pow 2 he
      obtain ⟨five, hf, _⟩ := localLog_exists_of_generated (q := 2 ^ e) (g := 5)
        ((by decide : Nat.Coprime 5 2).pow_right _) true (fun _ => h4)
        (signedRepresentative_is_five_power he)
      simp only [beq_iff_eq, ite_eq_right h, hf]
      exact ⟨_, rfl, complete_two_pair he hd hs hf⟩
  · simp only [dite_eq_right he, pure, Except.pure]
    refine ⟨[], rfl, by simp, fun a b ha hb _ => ?_, by simp⟩
    interval_cases e
    · exact Nat.modEq_one
    · exact (Nat.odd_iff.mp (show a.Coprime 2 from ha).odd_of_right).trans
        (Nat.odd_iff.mp (show b.Coprime 2 from hb).odd_of_right).symm

private theorem scan_result {α β : Type} (xs : List α)
    (step : α → Option β × Unit → Except String (ForInStep (Option β × Unit)))
    (each : ∀ x, (∃ y, step x (none, ()) = .ok (.done (some y, ()))) ∨
      step x (none, ()) = .ok (.yield (none, ())))
    {y : β} (ok : forIn xs (none, ()) step = .ok (some y, ())) :
    ∃ x, step x (none, ()) = .ok (.done (some y, ())) := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    rcases each x with ⟨z, hz⟩ | skip
    · rw [hz] at ok
      cases ok
      exact ⟨x, hz⟩
    · rw [skip] at ok
      exact ih ok

private theorem complete_local {p e : ℕ} (hp : p.Prime) (hd : p ^ e ∣ n) :
    ∃ cs, localLogs hp hd = .ok cs ∧ Complete (p ^ e) cs := by
  by_cases odd : p = 2
  · subst p
    exact complete_two hd
  let : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let pass (g : ℕ) := (p * (p - 1)).primeFactorsList.eraseDups.all
    (fun l => Nat.powMod g (p * (p - 1) / l) (p * p) != 1)
  let step (g : ℕ) (_ : Option (List (Component n)) × Unit) :
      Except String (ForInStep (Option (List (Component n)) × Unit)) := do
    if hg : g.Coprime p then
      if pass g then
        let log ← localLog (p ^ e) g (hg.pow_right e) false (by simp)
        return .done (some [⟨p ^ e, hd, log⟩], ())
    return .yield (none, ())
  have done (g : ℕ) (hg : g.Coprime p) (h : pass g = true) :
      ∃ ys, step g (none, ()) = .ok (.done (some ys, ())) ∧ Complete (p ^ e) ys := by
    have full := full_order_of_full_order_mod_prime_sq hp odd hg
      ((conreyGeneratorTest_iff hp hg).mp h) e
    obtain ⟨log, ok⟩ := localLog_odd_of_generatorTest hp odd hg e h
    simp only [step, dite_eq_left hg, h, ite_true, ok, bind, Except.bind, pure, Except.pure]
    exact ⟨_, rfl, complete_single _ (unsignedRepresentative_is_power_of_full_order _ full) ok hd⟩
  let r : Std.Legacy.Range := [2:p * p]
  obtain ⟨g, lo, hi, hg, test⟩ := conreyGenerator_exists hp odd
  have mem : g ∈ List.range' r.start r.size r.step := by
    simp only [r, Std.Legacy.Range.size, List.mem_range'_1, Nat.add_sub_cancel, Nat.div_one]
    omega
  have each : ∀ x, (∃ y, step x (none, ()) = .ok (.done (some y, ()))) ∨
      step x (none, ()) = .ok (.yield (none, ())) := by
    intro x
    by_cases hx : x.Coprime p
    · by_cases hh : pass x = true
      · exact Or.inl ((done x hx hh).imp fun _ h => h.1)
      · exact Or.inr (by simp [step, hh, pure, Except.pure])
    · exact Or.inr (by simp [step, hx, pure, Except.pure])
  obtain ⟨logs, ok⟩ := scan_some _ step
    ⟨g, mem, (done g hg test).imp fun _ h => h.1⟩ each
  obtain ⟨x, hx⟩ := scan_result _ _ each ok
  refine ⟨logs, ?_, ?_⟩
  · unfold localLogs
    simp only [dite_eq_right odd, Std.Legacy.Range.forIn_eq_forIn_range']
    dsimp only [r, step, pass] at ok
    rw [ok]
    rfl
  · by_cases hc : x.Coprime p
    · by_cases ht : pass x = true
      · obtain ⟨ys, hy, hys⟩ := done x hc ht
        cases hy.symm.trans hx
        exact hys
      · simp [step, ht, pure, Except.pure] at hx
    · simp [step, hc, pure, Except.pure] at hx

private theorem complete_list (ps : List ℕ) (primes : ∀ p ∈ ps, p.Prime) (nodup : ps.Nodup) :
    ∃ cs : List (Component n), Complete (ps.map (fun p => p ^ n.factorization p)).prod cs ∧
      ∀ init, forIn' (m := Except String) ps init (fun p h acc => do
        let next ← localLogs (primes p h) (Nat.ordProj_dvd n p)
        return .yield (acc ++ next)) = .ok (init ++ cs) := by
  induction ps with
  | nil =>
    refine ⟨[], ⟨by simp, fun _ _ _ _ _ => Nat.modEq_one, by simp⟩, ?_⟩
    simp [pure, Except.pure]
  | cons p ps ih =>
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp nodup
    have hp := primes p List.mem_cons_self
    have rest (q) (h : q ∈ ps) := primes q (List.mem_cons_of_mem _ h)
    obtain ⟨cs, ok, hcs⟩ := complete_local hp (Nat.ordProj_dvd n p)
    obtain ⟨ds, hds, loop⟩ := ih rest nd
    have cop : (p ^ n.factorization p).Coprime (ps.map (fun p => p ^ n.factorization p)).prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact ((Nat.coprime_primes hp (rest q hq)).mpr (by rintro rfl; contradiction)).pow _ _
    refine ⟨cs ++ ds, hcs.append hds cop, fun init => ?_⟩
    rw [List.forIn'_cons]
    simp only [ok, bind, Except.bind, pure, Except.pure, ← List.append_assoc]
    exact loop _

private theorem distinct_primes (xs : List ℕ) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct_primes _⟩
termination_by xs.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_filter_le ..)

private theorem complete_characterAt [NeZero n] {f} (hf : characterAt n = .ok f) :
    ∃ cs : List (Component n), Complete n cs ∧ f = fun a => characterTable n a cs := by
  let ps := n.primeFactorsList.eraseDups
  have primes (p : ℕ) (h : p ∈ ps) : p.Prime :=
    Nat.prime_of_mem_primeFactorsList (List.mem_eraseDups.mp h)
  have nd : ps.Nodup := distinct_primes _
  have prod : (ps.map fun p => p ^ n.factorization p).prod = n := by
    have eq : ps.toFinset = n.primeFactors := by
      ext p
      simp [ps]
    rw [← List.prod_toFinset _ nd, eq]
    exact (Nat.prod_primeFactors_pow_factorization (NeZero.ne n)).symm
  obtain ⟨cs, complete, run⟩ := complete_list (n := n) ps primes nd
  rw [prod] at complete
  have h := run []
  unfold characterAt at hf
  simp only [dite_eq_right (NeZero.ne n)] at hf
  dsimp only [ps, primes] at h
  rw [h] at hf
  cases hf
  exact ⟨cs, complete, rfl⟩

private theorem weightedLog_eq [NeZero r] (c : Component n) (a : ℕ)
    (hd : (weightAt a c).denominator ∣ r) :
    ZMod.stdAddChar (1 : ZMod r) ^ (weightedLog (weightAt a c) hd).scalar =
      root c ^ coord c a := by
  let e := coord c a
  let m := c.log.order
  let g := e.gcd m
  let d := m / g
  have hdm : g ∣ m := Nat.gcd_dvd_right ..
  have hde : g ∣ e := Nat.gcd_dvd_left ..
  have hrd : d ∣ r := hd
  let : NeZero m := ⟨c.log.positive.ne'⟩
  let : NeZero d := ⟨(weightAt a c).positive.ne'⟩
  change ZMod.stdAddChar (1 : ZMod r) ^ (e / g * (r / d)) =
    ZMod.stdAddChar (1 : ZMod m) ^ e
  rw [Nat.mul_comm, pow_mul, root_stride r d _ (Nat.mul_div_cancel' hrd).symm,
    ← root_stride m d g (Nat.div_mul_cancel hdm).symm, ← pow_mul, Nat.mul_div_cancel' hde]

private theorem weighted_product [NeZero r] (ts : List (WeightedLog n r)) (x : ℕ) :
    ZMod.stdAddChar (1 : ZMod r) ^ logSum ts x =
      (ts.map (fun t => (ZMod.stdAddChar (1 : ZMod r) ^ t.scalar) ^ coord t.component x)).prod := by
  induction ts with
  | nil => simp [logSum]
  | cons t ts ih =>
    simp only [logSum, List.map_cons, List.sum_cons, List.prod_cons, pow_add, pow_mul] at ih ⊢
    rw [ih]
    rfl

private theorem pairing_eq [NeZero n] (cs : List (Component n)) (a : ℕ)
    {χ : DirichletCharacter ℂ n} (h : (characterTable n a cs).val.Presents χ)
    {x : ℕ} (hx : x.Coprime n) : χ (x : ZMod n) = pairing cs a x := by
  let ws := cs.map (weightAt a)
  let r := commonOrder ws
  have hr := commonOrder_spec ws
  let : NeZero r := ⟨hr.1.ne'⟩
  let ts := ws.attach.map fun w => weightedLog w.val (hr.2 _ w.property)
  have eval := h.eval_common (m := r) (dvd_refl _) x hx
  have entry : (characterTable n a cs).val.exponent x = logSum ts x % r := by
    simp [characterTable, Character.exponent, getElem!_pos, Nat.mod_lt _ (NeZero.pos n),
      logSum_mod, Nat.Coprime, hx.gcd_eq_one, ts, ws, r]
  rw [eval, commonExponent, entry]
  change ZMod.stdAddChar (1 : ZMod r) ^ (r / r * (logSum ts x % r)) = _
  have mod := pow_mod_orderOf (ZMod.stdAddChar (1 : ZMod r)) (logSum ts x)
  rw [← (stdAddChar_primitive r).eq_orderOf] at mod
  rw [Nat.div_self hr.1, one_mul, mod, weighted_product]
  let f (w : LocalWeight n) := root w.component ^ (coord w.component a * coord w.component x)
  have eq : (ts.map (fun t => (ZMod.stdAddChar (1 : ZMod r) ^ t.scalar) ^ coord t.component x)) =
      ws.attach.map (fun w => f w.val) := by
    dsimp only [ts]
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    obtain ⟨w, hw⟩ := w
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hw
    simp only [Function.comp_apply, weightedLog_eq, f, pow_mul]
    rfl
  rw [eq]
  change (ws.attach.map (f ∘ Subtype.val)).prod = _
  rw [← List.map_map, List.attach_map_subtype_val]
  simp only [ws, List.map_map]
  rfl

/-- The labels computed by the Conrey pairing include every complex character. -/
theorem characterAt_surjective {n : ℕ} [NeZero n] {f} (hf : characterAt n = .ok f)
    (χ : DirichletCharacter ℂ n) : ∃ a ∈ characterLabels n, (f a).val.Presents χ := by
  obtain ⟨cs, complete, rfl⟩ := complete_characterAt hf
  let label (u : (ZMod n)ˣ) := if (u : ZMod n).val = 0 then n else (u : ZMod n).val
  have cast (u : (ZMod n)ˣ) : (label u : ZMod n) = u := by
    unfold label
    split
    · next h => rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val (u : ZMod n), h, Nat.cast_zero]
    · exact ZMod.natCast_zmod_val _
  have cop (u) : (label u).Coprime n :=
    (ZMod.isUnit_iff_coprime ..).mp (by rw [cast]; exact u.isUnit)
  have mem (u) : label u ∈ characterLabels n := by
    have hi := ZMod.val_lt (u : ZMod n)
    have pos := NeZero.pos n
    have bounds : 1 ≤ label u ∧ label u < 1 + n := by
      unfold label
      split <;> omega
    simp [characterLabels, bounds, (cop u).gcd_eq_one]
  have exists_char (u : (ZMod n)ˣ) :
      ∃ ψ : DirichletCharacter ℂ n, (characterTable n (label u) cs).val.Presents ψ :=
    TargetLaws.exists_character (l := (n, label u)) (characterTable n (label u) cs).property
  choose ψ hψ using exists_char
  have inj : Function.Injective ψ := by
    intro u v e
    have eq : label u ≡ label v [MOD n] := by
      apply complete.separates _ _ (cop _) (cop _)
      intro c hc
      obtain ⟨x, hx, eval⟩ := complete.test c hc
      apply (root_pow c).mp
      rw [← eval, ← eval, ← pairing_eq _ _ (hψ u) hx, ← pairing_eq _ _ (hψ v) hx, e]
    apply Units.ext
    rw [← cast u, ← cast v]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr eq
  have card : Nat.card (ZMod n)ˣ = Nat.card (DirichletCharacter ℂ n) := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  obtain ⟨u, rfl⟩ := ((Nat.bijective_iff_injective_and_card ψ).mpr ⟨inj, card⟩).surjective χ
  exact ⟨label u, mem u, hψ u⟩

private theorem commonOrder_dvd {ws : List (LocalWeight n)}
    (h : ∀ w ∈ ws, w.denominator ∣ r) : commonOrder ws ∣ r := by
  induction ws with
  | nil => exact one_dvd _
  | cons w ws ih =>
    exact Nat.lcm_dvd (h _ List.mem_cons_self) (ih fun x hx => h _ (List.mem_cons_of_mem w hx))

/-- The denominator computed by the Conrey pairing is the exact character order. -/
theorem characterAt_orderOf {n : ℕ} [NeZero n] {f} (hf : characterAt n = .ok f)
    {a} (_ha : a ∈ characterLabels n) {χ : DirichletCharacter ℂ n}
    (present : (f a).val.Presents χ) : (f a).val.order = orderOf χ := by
  apply Nat.dvd_antisymm
  · obtain ⟨cs, complete, rfl⟩ := complete_characterAt hf
    change commonOrder (cs.map (weightAt a)) ∣ orderOf χ
    apply commonOrder_dvd
    intro w hw
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hw
    obtain ⟨x, hx, eval⟩ := complete.test c hc
    have fin : IsOfFinOrder (root c) :=
      orderOf_pos_iff.mp (by rw [root_order]; exact c.log.positive)
    have den : (weightAt a c).denominator = orderOf (root c ^ coord c a) := by
      rw [fin.orderOf_pow, root_order, Nat.gcd_comm]
      rfl
    rw [den, ← eval, ← pairing_eq cs a present hx]
    apply orderOf_dvd_of_pow_eq_one
    change (χ (ZMod.unitOfCoprime x hx)) ^ orderOf χ = 1
    rw [← MulChar.pow_apply_coe, pow_orderOf_eq_one, MulChar.one_apply_coe]
  · apply orderOf_dvd_of_pow_eq_one
    let : NeZero (f a).val.order := ⟨present.order_ne_zero⟩
    apply MulChar.ext
    intro u
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe, present.onUnits u, stdAddChar_natCast,
      ← pow_mul, Nat.mul_comm, pow_mul, (stdAddChar_primitive _).pow_eq_one, one_pow]

/-- A presentation already witnesses that the numeric label passes the input checks. -/
public theorem IsConrey.valid {N a : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : IsConrey a χ) : 0 < a ∧ a ≤ N ∧ a.Coprime N := by
  obtain ⟨cs, c, h, _⟩ := hχ
  unfold lookupTarget characterCatalogue at h
  split at h
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›
    decide
  unfold generalCharacterCatalogue at h
  split at h
  · contradiction
  · next valid => simpa [Nat.pos_iff_ne_zero, Nat.Coprime, and_assoc] using valid

end WeightTwoCusps.Eisenstein.CuspBasis.Search
