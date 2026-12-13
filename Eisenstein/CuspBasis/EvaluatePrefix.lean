module

public import Eisenstein.CuspBasis.QuadraticPrefix
public meta import Eisenstein.CuspBasis.QuadraticPrefix
public meta import Mathlib.Util.Qq

/-! # Proof-producing evaluation of rational Eisenstein product prefixes -/

public meta section

open Lean Meta Qq Mathlib.Meta.NormNum

namespace WeightTwoCusps.Eisenstein.Tactic

/-- Expose only the requested outer constructor, preserving its subexpressions. -/
private partial def exposeHead (head : Name) (x : Expr) : MetaM Expr := do
  checkSystem "cusp product prefix"
  if x.isAppOf head then return x
  if let .letE _ _ v b _ := x then return ← exposeHead head (b.instantiate1 v)
  if x.headBeta != x then return ← exposeHead head x.headBeta
  let some b ← unfoldDefinition? x (ignoreTransparency := true)
    | throwError "expected {head} in {x}"
  if b == x then throwError "expected {head} in {x}"
  exposeHead head b

private structure Table where
  values : Thunk (List Rat)
  list : Expr
  proof : Expr
  analytic : Expr
  deriving Inhabited

private def certifyTable (values : Thunk (List Rat)) (proof analytic : Expr)
    (materialize := true) : MetaM Table := do
  let some (_, _, rhs) := (← inferType proof).eq? | unreachable!
  let model := rhs.appArg!
  if !materialize then return ⟨values, model, proof, analytic⟩
  let literal ← mkListLit q(ℚ) (values.get.map mkRawRatLit)
  let checked ← withOptions (Lean.Elab.async.set · false) <|
    mkAuxLemma [] (← mkEq model literal) (← mkEqRefl literal)
  let result ← mkAppM ``replace_rat_prefix #[proof, mkConst checked]
  return ⟨values, literal, ← mkAuxTheorem (← inferType result) result,
    ← mkAuxTheorem (← inferType analytic) analytic⟩

private def pnatValue (e : Expr) : MetaM Nat := do
  let some n ← getNatValue? (← whnf (← mkAppM ``PNat.val #[e])) | failure
  return n

private def overDenominator (values : List Rat) (d : Nat) : List Int :=
  values.map (fun v ↦ v.num * (d / v.den : Nat))

private def scaledTable (a : Table) : MetaM (Nat × Expr × Expr) := do
  let d := a.values.get.foldl (fun n v ↦ n.lcm v.den) 1
  let xs := toExpr (overDenominator a.values.get d)
  let model ← mkAppM ``scaledRats #[toExpr d, xs]
  let h ← mkAuxLemma [] (← mkEq a.list model) (← mkEqRefl a.list)
  return (d, xs, ← mkAppM ``replace_rat_prefix #[a.proof, mkConst h])

private def charSigns (χ level : Expr) : MetaM (Nat × List Nat × Expr) := do
  let some N ← getNatValue? (← whnf level) | throwError "expected a numeric character level in {level}"
  if N != 1 then
    if let some c ← observing? (exposeHead ``CharacterKernel.characterOfExponents χ) then
      let table ← exposeHead ``exponentTableHom c.appArg!
      let args := table.getAppArgs
      let xs := args[args.size - 3]!
      let some values ← getListLitOf? xs getNatValue?
        | throwError "expected a literal table of character exponents in {xs}"
      let proof ← mkAppM ``exponent_sign #[xs, args[args.size - 2]!, args.back!]
      return (N, values.toList, proof)
  return (N, [], ← mkAppM ``principal_sign #[level])

private def factorTable (p : Nat) (factor : Expr) (bernoulli : Option (Nat × Expr) := none)
    (materialize := true) :
    MetaM Table := do
  let f ← exposeHead ``productFactor factor
  let args := f.getAppArgs
  let k := args[args.size - 4]!
  let a := args[args.size - 3]!
  let b := args[args.size - 2]!
  let t := args[args.size - 1]!
  let w ← pnatValue k
  let d ← pnatValue t
  let analytic ← mkAppM ``analyticAt_cuspFunction_productFactor #[k, a, b, t]
  let (v, xs, ha) ← charSigns a args[1]!
  let (u, ys, hb) ← charSigns b args[0]!
  if u == 1 && v == 1 then
    let he ← mkDecideProof (← mkAppM ``Even #[toExpr w])
    let proof ← match bernoulli with
      | some (size, h) => do
        let hk ← mkDecideProof (← mkAppM ``LT.lt #[toExpr w, toExpr size])
        mkAppM ``first_coeffs_principal_with_table #[k, t, a, b, he, toExpr p, h, hk]
      | none => mkAppM ``first_coeffs_principal #[k, t, a, b, he, toExpr p]
    return ← certifyTable (principalTable w d p) proof analytic materialize
  let mut proof ← mkAppM ``first_coeffs_signed #[k, t, a, b, toExpr xs, toExpr ys, ha, hb]
  for _ in [:2] do
    let domain := (← whnf (← inferType proof)).bindingDomain!
    proof := mkApp proof (← mkDecideProof domain)
  certifyTable (signedTable u v xs ys w d p) (mkApp proof (toExpr p)) analytic materialize

/-- A checked prefix of a single factor, including its Bernoulli constant. -/
def rationalFactorPrefix (f : Expr) (p : Nat) : MetaM (List Rat × Simp.Result) := do
  let tab ← factorTable p f
  let some (_, _, rhs) := (← inferType tab.proof).eq? | unreachable!
  return (tab.values.get, { expr := rhs, proof? := some tab.proof })

private def columnTable (p : Nat) (factor : Expr → MetaM (Table × Nat × Expr × Expr))
    (column : Expr) : MetaM Table := do
  if column.isAppOf ``productFactor then return (← factor column).1
  let c ← exposeHead ``productColumn column
  let #[w,prime,f,g] := c.getAppArgs | failure
  unless (← pnatValue prime) == 1 do failure
  let (a, da, xs, ha) ← factor f
  let (b, db, ys, hb) ← factor g
  let values := ratProduct p a.values.get b.values.get
  let zs := toExpr (overDenominator values (da * db))
  let positive (d : Nat) := do mkDecideProof (← mkAppM ``Ne #[toExpr d, toExpr 0])
  let check ← mkAppM ``packedProductCheck #[toExpr p, xs, ys, zs]
  let ok ← mkAuxLemma [] (← mkEq check (toExpr true)) (← mkEqRefl (toExpr true))
  let proof ← mkAppM ``first_coeffs_packed_column #[w, toExpr p, f, g, toExpr da, toExpr db,
    xs, ys, zs, a.analytic, b.analytic, ha, hb, ← positive da, ← positive db,
    ← mkEqRefl (toExpr p), mkConst ok]
  let analytic ← mkAppM ``analyticAt_cuspFunction_productColumn_one #[w, a.analytic, b.analytic]
  certifyTable values proof analytic

/-- Read one scalar using a proof of its rational value in ℂ. -/
def readRationalScalar (s : Q(ℂ)) : MetaM (Rat × Expr) := do
  let mut rules : SimpTheorems := {}
  rules ← rules.addConst ``cyclotomicValue_singleton
  let ctx ← Simp.mkContext {} (simpTheorems := #[rules])
    (congrTheorems := ← getSimpCongrTheorems)
  let (simple, _) ← simp s ctx
  let x : Q(ℂ) := simple.expr
  let ⟨v, _, _, h⟩ ← deriveRat x q(inferInstanceAs (DivisionRing ℂ))
  let he := mkAppN (mkConst ``eq_unpack_of_isRat) #[x, toExpr v.den, toExpr v.num, h]
  return (v, ← mkEqTrans (← simple.getProof) he)

private partial def sumTable (p : Nat) (column : Expr → MetaM Table) (terms : Expr)
    (materialize := true) : MetaM Table := do
  checkSystem "cusp product prefix"
  let list ← whnf terms
  if list.isAppOf ``List.nil then
    return ← certifyTable (List.replicate p (0 : ℚ)) (← mkAppM ``first_coeffs_nil_column #[toExpr p])
      (mkConst ``analytic_nil_column) materialize
  let #[_, pair, tail] := list.getAppArgs | failure
  let pair ← whnf pair
  let #[_, _, s, f] := pair.getAppArgs | failure
  let (v, hs) ← readRationalScalar s
  let a ← column f
  let b ← sumTable p column tail materialize
  let proof ← mkAppM ``first_coeffs_cons_column #[toExpr p, s, mkRawRatLit v, hs, f, tail,
    a.list, b.list, a.analytic, b.analytic, a.proof, b.proof]
  let analytic ← mkAppM ``analytic_cons_column #[s, f, tail, a.analytic, b.analytic]
  certifyTable (addColumn v a.values.get b.values.get) proof analytic materialize

private def memoTable {α : Type} (build : Expr → MetaM α) : MetaM (Expr → MetaM α) := do
  let cache ← IO.mkRef ({} : ExprMap α)
  return fun x => do
    if let some result := (← cache.get)[x]? then return result
    let result ← build x
    cache.modify (·.insert x result)
    return result

/-- Share factor, convolution and optional Bernoulli tables across a family of forms. -/
def productPrefixEvaluatorWith (p : Nat) (maxPrincipalWeight : Option Nat) :
    MetaM (Expr → MetaM (List Rat × Simp.Result)) := do
  let bernoulli ← maxPrincipalWeight.mapM fun k => do
    let size := k + 1
    let data ← mkArrayLit q(ℚ) ((bernoulliTable size).toList.map mkRawRatLit)
    let table ← mkAppM ``bernoulliTable #[toExpr size]
    return (size, ← mkAuxTheorem (← mkEq table data) (← mkEqRefl data))
  let factor ← memoTable fun f => do
    let table ← factorTable p f bernoulli
    return (table, ← scaledTable table)
  let column ← memoTable (columnTable p factor)
  return fun f => do
    let sum ← exposeHead ``productCombination f
    let table ← sumTable p column sum.appArg!
    let some (_, _, rhs) := (← inferType table.proof).eq? | unreachable!
    return (table.values.get, { expr := rhs, proof? := some table.proof })

/-- Check each distinct factor and convolution once at this precision. -/
def productPrefixEvaluator (p : Nat) : MetaM (Expr → MetaM (List Rat × Simp.Result)) :=
  productPrefixEvaluatorWith p none

/-- Produce a theorem for the whole rational series expression. Literal numerals
are evaluated at the precision a subsequent coefficient query requests. -/
def rationalWindowEvaluator (p : Nat) : MetaM (Expr → MetaM Simp.Result) := do
  let factor ← memoTable fun f => factorTable p f (materialize := false)
  let column ← memoTable fun c => do
    if c.isAppOf ``productFactor then return ← factor c
    let #[w, prime, f, g] := (← exposeHead ``productColumn c).getAppArgs | failure
    unless (← pnatValue prime) == 1 do failure
    let a ← factor f
    let b ← factor g
    let proof ← mkAppM ``first_coeffs_rat_product #[w, toExpr p, f, g, a.list, b.list,
      a.analytic, b.analytic, a.proof, b.proof]
    let analytic ← mkAppM ``analyticAt_cuspFunction_productColumn_one #[w, a.analytic, b.analytic]
    certifyTable (ratProduct p a.values.get b.values.get) proof analytic false
  return fun f => do
    let sum ← exposeHead ``productCombination f
    let table ← sumTable p column sum.appArg! false
    let window ← mkAppM ``rationalWindow #[f, table.list, table.proof]
    return { expr := window, proof? := some table.proof }

/-- A single certified prefix, using rational tables for principal and real characters. -/
def rationalProductPrefix (f : Expr) (p : Nat) : MetaM (List Rat × Simp.Result) := do
  (← productPrefixEvaluator p) f

/-- Verify every external entry against the exact table, preserving the producer's
numeral notation in the generated theorem. -/
def checkRationalHint (table : Simp.Result) (values : Expr) : MetaM (Option Simp.Result) := do
  if ← withReducible (isDefEq table.expr values) then
    return some { table with expr := values }
  let mut list := values
  let mut entries := #[]
  repeat
    checkSystem "cusp product coefficient hints"
    let node ← whnf list
    if node.isAppOf ``List.nil then break
    let_expr List.cons _ x xs := node | return none
    let (_, hx) ← readRationalScalar x
    entries := entries.push hx
    list := xs
  let mut h ← mkEqRefl q(([] : List ℂ))
  let cons := mkApp (mkConst ``List.cons [.zero]) q(ℂ)
  for hx in entries.reverse do
    h ← mkCongr (← mkCongrArg cons hx) h
  let some (_, _, normal) := (← inferType h).eq? | unreachable!
  unless ← isDefEq normal table.expr do return none
  return some { expr := values, proof? := some (← mkEqTrans (← table.getProof) (← mkEqSymm h)) }

end WeightTwoCusps.Eisenstein.Tactic
