module

public import Eisenstein.CuspBasis.Search.LevelOneOutput
public import Eisenstein.CuspBasis.Search.SharedTables
public import Eisenstein.CuspBasis.Search.StandardFactors
public meta import Eisenstein.CuspBasis.Search.StandardFactors
public meta import Eisenstein.CuspBasis.Search
public meta import Dimension.Character.Specializations
public meta import Mathlib.Util.Qq
public meta import Lean.Elab.Tactic

/-! Reify the native full-level run for kernel checking. -/

public meta section
open Lean Meta Elab Tactic Qq Mathlib.Meta.NormNum
namespace WeightTwoCusps.Eisenstein.CuspBasis

initialize registerTraceClass `cusp_basis.timing

-- An immediately following coefficient attribute can reuse the producer's data.
-- The run theorem is the key, and every row is checked against its basis argument.
private initialize selections : EnvExtension (NameMap Search.BasisData) ←
  registerEnvExtension (pure {}) (asyncMode := .local)

private def quoteFactor (f : Factor) : Expr :=
  mkAppN (mkConst ``Factor.mk) #[toExpr f.weight, toExpr f.alpha, toExpr f.beta, toExpr f.dilation]

private def quoteProduct (c : Search.ProductColumn) : Expr :=
  mkApp2 (mkConst ``Search.ProductColumn.mk) (toExpr c.prime)
    (mkApp2 (mkConst ``Product.mk) (quoteFactor c.factors.left) (quoteFactor c.factors.right))

private def quotePoly (p : Poly) := mkListLit q(ℚ) (p.map mkRawRatLit)

private def quoteColumn (v : Search.Column) : MetaM Expr := do
  mkArrayLit q(Poly) (← v.toList.mapM quotePoly)

private def quoteChannel (a : Search.IntegerChannel) := mkApp2 (mkConst ``Search.IntegerChannel.mk)
  (toExpr a.numerators) (toExpr a.denominator)

private def quotePlan (plan : Search.ProductPlan) : MetaM Expr := do
  match plan with
  | .direct a b =>
    return mkApp2 (mkConst ``Search.ProductPlan.direct)
      (← mkListLit q(Search.IntegerChannel) (a.map quoteChannel))
      (← mkListLit q(Search.IntegerChannel) (b.map quoteChannel))
  | .packed rows =>
    let rows ← rows.mapM fun row => mkListLit q(Search.PackedChannel) <| row.map fun p =>
      mkAppN (mkConst ``Search.PackedChannel.mk) #[toExpr p.length, toExpr p.bits, toExpr p.base,
        toExpr p.digits, toExpr p.bias, toExpr p.denominator,
        quoteChannel p.left, quoteChannel p.right]
    return mkApp (mkConst ``Search.ProductPlan.packed)
      (← mkListLit q(List Search.PackedChannel) rows)

private def quoteCoordinates (col : Search.Coordinates) : MetaM Expr := do
  let entries ← col.toList.mapM fun (i,p) => do mkAppM ``Prod.mk #[toExpr i, ← quotePoly p]
  mkArrayLit q(ℕ × Poly) entries

private def quoteBasis (b : Search.BasisData) : MetaM Expr := do
  let ts ← mkArrayLit q(Search.ProductColumn) (b.products.toList.map quoteProduct)
  let xs ← b.coordinates.toList.mapM quoteCoordinates
  return mkAppN (mkConst ``Search.BasisData.mk) #[toExpr b.level, toExpr b.weight, toExpr b.conrey,
    toExpr b.sturmBound, toExpr b.fieldOrder, ts, ← mkArrayLit q(Search.Coordinates) xs,
    toExpr b.pivotRows]

private def checkedReduction (stage : String) (lhs rhs : Expr) : MetaM Expr := do
  let start ← IO.monoMsNow
  try
    let name ← withOptions (Lean.Elab.async.set · false) <|
      mkAuxLemma [] (← mkEq lhs rhs) (← mkEqRefl rhs)
    return mkConst name
  catch e =>
    throwError "cusp_basis: {stage}: {e.toMessageData}"
  finally
    trace[cusp_basis.timing] "{stage}: {(← IO.monoMsNow) - start} ms"

/-- Discharge one equality argument of a partially applied certificate. -/
private def checkArgument (stage : String) (fn : Expr) : MetaM Expr := do
  let .forallE _ type _ _ ← whnf (← inferType fn) | failure
  let some (_, lhs, rhs) := type.eq? | throwError "cusp_basis: expected an equality at {stage}"
  return mkApp fn (← checkedReduction stage lhs rhs)

private structure RationalWindow where
  values : Search.Column
  coefficients : Expr
  denominator : Nat
  numerators : Expr
  deriving Inhabited

private def packedWindow (product : Expr) (degree : ℕ) (a b : Search.IntegerChannel)
    (ha hb : Expr) : MetaM (RationalWindow × Expr) := do
  let packet := (Search.packedChannel a b (degree+1)).val
  let nums := (List.range (degree+1)).map fun n =>
    ((packet.digits >>> (packet.bits * n)) % packet.base) - packet.bias
  let zs := toExpr nums
  let d := a.denominator * b.denominator
  let xs := mkApp2 (mkConst ``Search.integerRow) (toExpr d) zs
  let cert := mkAppN (mkConst ``Search.rationalProductColumn)
    #[product, toExpr degree, quoteChannel a, quoteChannel b, ha, hb, zs]
  let cert ← checkArgument "product length" cert
  let cert ← checkArgument "packed product" cert
  return (⟨(Search.integerRow d nums).toArray, xs, d, zs⟩, cert)

/-- The span test also reads candidates it discards. Once the span has full
Sturm rank, the executable stops immediately after the last retained column. -/
private def selectionProducts (b : Search.BasisData) : Array Search.ProductColumn := Id.run do
  let all := (Search.levelOneCandidates b.weight).toList.map Subtype.val
  if b.products.size == b.sturmBound + 1 then
    if let some last := b.products.back? then
      return (all.take (all.idxOf last + 1)).toArray
  return all.toArray

private def checkedColumns (b : Search.BasisData) (queries : List (ℕ × ℕ)) (selection := false) :
    MetaM (Expr × Array RationalWindow) := do
  let products := if selection then selectionProducts b else b.products
  let n := products.foldl
    (fun n c => max n (max c.factors.left.weight c.factors.right.weight)) 0 + 1
  let numbers := WeightTwoCusps.Eisenstein.Tactic.bernoulliTable n
  let oracle := Search.tableBernoulli n numbers rfl
  let bern ← if n ≤ 64 then pure (mkConst ``Search.sharedBernoulli) else do
    let bs ← mkArrayLit q(ℚ) (numbers.toList.map mkRawRatLit)
    let hbs ← checkedReduction "Bernoulli table"
      (mkApp (mkConst ``Search.bernoulliCheck) bs) (toExpr true)
    pure (mkApp2 (mkConst ``Search.verifiedBernoulli) bs hbs)
  let prec := queries.foldl (fun n (p,q) => max n (p*q)) 0
  let divs := Search.divisorTable prec
  let div ← if prec ≤ 99 then pure (mkConst ``Search.sharedDivisors) else do
    let ds := toExpr divs
    let eq ← checkedReduction "divisors" (mkApp (mkConst ``Search.divisorTable) (toExpr prec)) ds
    pure (mkAppN (mkConst ``Search.tableDivisors) #[toExpr prec, ds, eq])
  let field := mkApp (mkConst ``Search.ValueField.ofOrder) (toExpr 1)
  let factors ← IO.mkRef ({} : ExprMap (List Search.IntegerChannel × Expr × Expr))
  let factor (f : Factor) (p : ℕ) := do
    let key := mkAppN (mkConst ``Search.levelOneFactorWith) #[div, bern, quoteFactor f, toExpr p]
    if let some v := (← factors.get)[key]? then return v
    if p == 99 && f.weight < 64 then
      let w := toExpr f.weight
      let hw ← mkDecideProof (← mkAppM ``LT.lt #[toExpr 2, w])
      let constant := mkApp2 (mkConst ``Search.standardConstant)
        (mkConst ``Search.sharedBernoulli) w
      let hc ← mkDecideProof (← mkAppM ``Ne #[constant, mkRawRatLit 0])
      let table := mkApp3 (mkConst ``Search.savedPrepared) w hw hc
      let nums := [Search.standardChannel Search.sharedBernoulli f.weight]
      let ints ← mkListLit q(Search.IntegerChannel) (nums.map quoteChannel)
      let check ← checkedReduction "standard factor channel" (← mkAppM ``Subtype.val #[table]) ints
      let proof ← mkEqTrans (← mkEqSymm check) (← mkAppM ``Subtype.property #[table])
      let entry := (nums, ints, ← mkAuxTheorem (← inferType proof) proof)
      factors.modify (·.insert key entry)
      return entry
    let ans ← if p == 99 then do
        let hw ← mkDecideProof (← mkAppM ``LT.lt #[toExpr 2, toExpr f.weight])
        pure <| mkAppN (mkConst ``Search.factorFromTable)
          #[bern, toExpr f.weight, toExpr p, mkConst ``Search.prefixDivisors,
            mkConst ``Search.prefixDivisors_ok, hw]
      else pure key
    let v := (Search.levelOneFactorWith (Search.tableDivisors prec divs rfl) oracle f p).val
    let c := v[0]!.headD 0
    let positive := v.toList.tail.map (fun p => (p.headD 0).num.natAbs)
    let constant := mkRawRatLit c
    let xs := toExpr positive
    let literal := mkApp2 (mkConst ``Search.principalCoefficients) constant xs
    let check ← checkedReduction s!"weight {f.weight} factor through {p}"
      (← mkAppM ``Subtype.val #[ans]) literal
    let h ← mkEqTrans (← mkEqSymm check) (← mkAppM ``Subtype.property #[ans])
    let nums := [Search.principalChannel c positive]
    let ints ← mkListLit q(Search.IntegerChannel) (nums.map quoteChannel)
    let model ← mkListLit q(Search.IntegerChannel)
      [mkApp2 (mkConst ``Search.principalChannel) constant xs]
    let hn ← checkedReduction "scaled factor numerators" model ints
    let hc ← mkDecideProof (← mkAppM ``Ne #[constant, mkRawRatLit 0])
    let hi ← mkEqTrans (← mkAppM ``Search.preparePrincipal #[constant, hc, xs]) hn
    let proof ← mkEqTrans (← mkEqSymm hi) (← mkCongrArg (mkConst ``Search.prepareFactor) h)
    let entry := (nums, ints, ← mkAuxTheorem (← inferType proof) proof)
    factors.modify (·.insert key entry)
    return entry
  let mut cached := mkApp (mkConst ``Search.levelOneColumnWith) bern
  let mut windows := #[]
  for c in products do
    let key := quoteProduct c
    for (p,q) in queries do
      if q != 1 && !b.products.contains c then continue
      let deg := q*c.prime*p
      let (answer, window) ← if deg < 12 then
          pure (mkAppN (mkConst ``Search.shortColumn) #[bern, key, toExpr p, toExpr q],
            (none : Option RationalWindow))
        else do
          let (a,left,ha) ← factor c.factors.left deg
          let (b,right,hb) ← factor c.factors.right deg
          match q == 1 && c.prime == 1, a, b with
          | true, [x], [y] =>
            let (w, cert) ← packedWindow key.appArg! p x y ha hb
            pure (cert, some w)
          | _, _, _ =>
            let model := mkAppN (mkConst ``Search.prepareProduct)
              #[field, left, right, toExpr (deg + 1)]
            let plan ← quotePlan (Search.prepareProduct (.ofOrder 1) a b (deg+1)).val
            let hp ← checkedReduction "integer convolution plan"
              (← mkAppM ``Subtype.val #[model]) plan
            pure (mkAppN (mkConst ``Search.levelOnePlannedColumn)
              #[key, toExpr p, toExpr q, left, right, ha, hb, plan, hp], none)
      let (literal, eq) ← match window with
        | some w => pure (← mkAppM ``List.toArray #[w.coefficients],
            ← mkAppM ``Subtype.property #[answer])
        | none => do
          let literal ← quoteColumn (Search.levelOneColumnWith oracle c p q).val
          let check ← checkedReduction
            s!"product {c.factors.left.weight} × {c.factors.right.weight}, q^{p}, T_{q}"
            (← mkAppM ``Subtype.val #[answer]) literal
          pure (literal, ← mkEqTrans (← mkEqSymm check) (← mkAppM ``Subtype.property #[answer]))
      if let some w := window then windows := windows.push w
      let proof ← mkAuxTheorem (← inferType eq) eq
      cached := mkAppN (mkConst ``Search.rememberColumn)
        #[cached, key, toExpr p, toExpr q, literal, proof]
  return (cached, windows)

private def parameters (k d : ℕ) : MetaM (Expr × Expr × Expr) := do
  let kw := toExpr k
  let dim := toExpr d
  let hk ← mkDecideProof (← mkAppM ``LE.le #[toExpr 2, kw])
  let hd ← mkDecideProof (← mkAppM ``Ne #[dim, toExpr 0])
  let count ← mkDecideProof (← mkEq (mkApp (mkConst ``CharacterDimension.levelOneCuspDim) kw) dim)
  return (hk, hd, count)

/-- Verify the candidate inputs through Sturm, independently of which products are kept. -/
def levelOneSturmReader (k : ℕ) : MetaM Expr := do
  if CharacterDimension.levelOneCuspDim k == 0 then
    return mkApp (mkConst ``Search.levelOneColumnFor) (toExpr k)
  let last := k / 12
  let products := (Search.levelOneCandidates k).map Subtype.val
  let input : Search.BasisData := ⟨1, k, 1, last, 1, products, #[], #[]⟩
  let (read, _) ← checkedColumns input [(last, 1), (last, 2)]
  return read

/-- Check the selected sparse basis without computing a longer Fourier window. -/
def levelOneCertificate (k d : ℕ) (sturm : Option Expr := none) : MetaM Expr := do
  let b ← ofExcept (Search.basis 1 k 1 false true)
  unless b.coordinates.size == d do
    throwError "cusp_basis: the goal has Fin {d}, but Lean computed dimension {b.coordinates.size}"
  let data ← quoteBasis b
  let read ← match sturm with
    | some table => pure table
    | none => pure (← checkedColumns b [(b.sturmBound,1), (b.sturmBound,2)] true).1
  let rhs ← mkAppOptM ``Except.ok #[some q(String), none, some data]
  let sel ← checkedReduction "ordered sparse basis"
    (mkAppN (mkConst ``Search.selectLevelOne) #[toExpr k, toExpr d, read]) rhs
  let (hk,hd,dim) ← parameters k d
  let run ← mkAppM ``Search.levelOne_selected #[hk, hd, dim, read, sel]
  let proof ← mkAuxTheorem (← inferType run) run
  if let .const name _ := proof.getAppFn then
    modifyEnv (selections.modifyState · (·.insert name b))
  mkAppM ``Search.levelOneSelectedBasis #[proof, ← mkEqRefl (toExpr d)]

/-- Check all products on a common denominator per output row. A column's integer
representation is checked once even when every sparse expression uses it. -/
private def checkSums (b : Search.BasisData) (data cols rows : Expr)
    (windows : Array RationalWindow) (values : Array Search.Column) (degree : ℕ) : MetaM Expr := do
  let scaled (q : ℚ) (d : ℕ) := q.num * ((d / q.den : ℕ) : ℤ)
  let lookups ← IO.mkRef ({} : Std.HashMap Nat Expr)
  let n := toExpr (degree+1)
  let rs ← b.coordinates.toList.zipIdx.mapM fun (xs,j) => do
    let width (t : ℕ × Poly) := (t.2.headD 0).den * windows[t.1-1]!.denominator
    let d := xs.foldl (fun d t => d.lcm (width t)) 1
    let terms ← xs.toList.mapM fun t => do
      let i := t.1-1
      let w := windows[i]!
      let s := t.2.headD 0
      let z := s.num * ((d / width t : ℕ) : ℤ)
      let term := mkAppN (mkConst ``Search.checkedTerm)
        #[cols, toExpr d, toExpr i, mkRawRatLit s, toExpr w.denominator, toExpr z, w.numerators]
      let term ← if let some h := (← lookups.get)[i]? then pure (mkApp term h) else do
        let t ← checkArgument "integer product coefficients" term
        lookups.modify (·.insert i t.appArg!)
        pure t
      checkArgument "sparse multiplier" term
    let ts ← mkListLit (mkApp2 (mkConst ``Search.CheckedTerm) cols (toExpr d)) terms
    let row := values[j]!.toList
    let literal ← mkListLit q(Poly) (← row.mapM quotePoly)
    let nums := toExpr (row.map fun v => scaled (v.headD 0) d)
    let cert := mkAppN (mkConst ``Search.checkedIntegerRow)
      #[cols, toExpr d, n, ts, ← quoteCoordinates xs, literal, nums]
    let cert ← checkArgument "sparse coordinates" cert
    let cert ← checkArgument "integer Fourier sums" cert
    checkArgument "rational Fourier values" cert
  let certs ← mkListLit (mkApp2 (mkConst ``Search.CheckedRow) cols n) rs
  let cert := mkAppN (mkConst ``Search.sumListRows_checked)
    #[cols, data, toExpr degree, certs, rows]
  let cert ← checkArgument "ordered coordinate rows" cert
  checkArgument "ordered Fourier rows" cert

/-- Certify only the requested wide window once the selector has been checked. -/
def levelOnePrefixes (basis : Expr) (k d : ℕ) : MetaM (Expr × Array Expr) := do
  let #[_, _, data, run, size] := basis.getAppArgs | failure
  let cache := selections.getState (← getEnv)
  let b ← match run.getAppFn.constName?.bind cache.find? with
    | some b => pure b
    | none => ofExcept (Search.basis 1 k 1 false true)
  let (read, windows) ← checkedColumns b [(99,1)]
  unless windows.size == b.products.size do
    throwError "cusp_basis: expected ordinary rational products"
  let expanded := b.coordinates.map
    (Search.coordinatePrefix (.ofOrder 1) 100 (windows.map (·.values)))
  let values ← expanded.toList.mapM fun row => do
    let xs ← row.toList.mapM fun p => match p with
      | [] => pure (mkRawRatLit 0)
      | [x] => pure (mkRawRatLit x)
      | _ => throwError "cusp_basis: expected a rational coefficient at full level"
    mkListLit q(ℚ) xs
  let qs ← mkArrayLit q(List ℚ) values
  let rows ← mkAppM ``Array.map #[mkConst ``Search.rationalColumn, qs]
  let cols ← mkListLit q(List Poly) (windows.toList.map (·.coefficients))
  let hw ← checkedReduction "product windows"
    (mkAppN (mkConst ``Search.listWindows) #[read, data, toExpr 99]) cols
  let hs ← checkSums b data cols rows windows expanded 99
  let eq ← mkAppM ``Search.expandedLevelOne_of_lists #[read, data, toExpr 99, hw, hs]
  let (hk,hd,dim) ← parameters k d
  let cert ← mkAppM ``Search.levelOne_prefixes
    #[hk, hd, dim, run, size, read, eq, ← mkEqRefl (toExpr d)]
  return (← mkAuxTheorem (← inferType cert) cert, values.toArray)

end WeightTwoCusps.Eisenstein.CuspBasis
