module

public import Eisenstein.Tactic.Tables
public meta import Eisenstein.Tactic.Tables
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.NormNum.Prime
public meta import Mathlib.Util.Qq
public meta import Lean.Elab.Tactic.Simproc

/-! # Reflection for the arithmetic in Eisenstein q-expansions -/

public meta section

open Lean Meta Simp Qq DirichletCharacter

namespace WeightTwoCusps.Eisenstein.Tactic

/-- Construct a product of prime-power factors together with its equality proof.
Primality, coprimality and the reconstruction of the index are kernel checked. -/
private def factorProof {u v : Q(ℕ)} (e : Q(ℕ))
    (ψ : Q(DirichletCharacter ℂ $u)) (φ : Q(DirichletCharacter ℂ $v)) (n : Nat) :
    MetaM (Expr × Expr) := do
  if n ≤ 1 then
    return (q((1 : ℂ)), q(twistedDivisorSum_one $e $ψ $φ))
  let p := n.minFac
  let mut m := n
  let mut r := 0
  while m % p == 0 do
    m := m / p
    r := r + 1
  have n' : Q(ℕ) := toExpr n
  have p' : Q(ℕ) := toExpr p
  have r' : Q(ℕ) := toExpr r
  have m' : Q(ℕ) := toExpr m
  -- Leave the cofactor to simp so distinct indices can share its cached proof.
  have z : Q(ℂ) := q(twistedDivisorSum $e $ψ $φ $m')
  let hn ← mkDecideProofQ q($n' = $p' ^ $r' * $m')
  let ⟨true, hp⟩ ← Mathlib.Meta.NormNum.deriveBool q(Nat.Prime $p')
    | throwError "invalid prime factor {p}"
  let hc ← mkDecideProofQ q(Nat.Coprime $p' $m')
  return (q((primePowerFactor ($ψ $p') (($φ $p') * ($p' : ℂ) ^ $e) $r') * $z),
    q(factor_step (e := $e) (ψ := $ψ) (φ := $φ) $hn $hp $hc rfl))

/-- Materialize the index list once before mapping the common coefficient formula. -/
simproc_decl coefficientRange (List.range _) := fun a => do
  have a : Q(List ℕ) := a
  let ~q(List.range $n) := a | return .continue
  let some k ← getNatValue? n | return .continue
  let xs := toExpr (List.range k)
  return .done { expr := xs, proof? := some (← mkEqRefl xs) }

/-- Opt-in simplification of a twisted divisor sum at a concrete positive index. -/
simproc_decl twistedDivisorSum_ofNat (twistedDivisorSum (R := ℂ) _ _ _ _) := fun a => do
  have a : Q(ℂ) := a
  let ~q(@twistedDivisorSum ℂ _ $u $v $e $ψ $φ $n) := a | return .continue
  let some k ← getNatValue? (← whnf n) | return .continue
  if k == 0 then return .continue
  let (value, proof) ← factorProof (u := u) (v := v) e ψ φ k
  return .visit { expr := value, proof? := some proof }

/-- Read a Bernoulli number from the proved recurrence table. -/
simproc_decl bernoulli'_ofNat (bernoulli' _) := fun a => do
  have a : Q(ℚ) := a
  let ~q(bernoulli' $n) := a | return .continue
  let some k ← getNatValue? (← whnf n) | return .continue
  have val : Q(ℚ) := Mathlib.Meta.NormNum.mkRawRatLit ((bernoulliTable (k + 1))[k]!)
  let h ← mkDecideProofQ q((bernoulliTable ($n + 1))[$n]! = $val)
  return .visit { expr := val, proof? := some q((bernoulli'_lookup $n).trans $h) }

end WeightTwoCusps.Eisenstein.Tactic
