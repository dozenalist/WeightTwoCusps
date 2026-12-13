module

public import Eisenstein.CuspBasis.Entries
public import Eisenstein.CuspBasis.SelectedLevelOne
public import Eisenstein.CuspBasis.Search.SpanningBasis
public import Eisenstein.CuspBasis.Search.Normalization
public meta import Eisenstein.CuspBasis.SelectedLevelOne
public import Eisenstein.CuspBasis.SelectedWindow
public meta import Eisenstein.CuspBasis.SelectedWindow
public import Eisenstein.CuspBasis.EvaluatePrefix
public import Eisenstein.Tactic.PrefixCache
public import WeightTwoCusps.Tactic.EtaSimps
public import WeightTwoCusps.Tactic.EtaCoefficient
public meta import Lean.Meta.Coe

/-! # Certified entry and coefficient lemmas for cusp bases

`@[cusp_basis_simps]` generates `b_0`, … and `b_0_first_coeffs`, … for a
concrete finite basis. For the product basis constructor, the entry lemma
identifies the underlying function with the actual Eisenstein expression.
The coefficient lemmas retain the original basis on the left. The
`eisenstein_cache` attribute makes the same proofs available to later
coefficient queries, including after importing the compiled module.
-/

public section

/-- Retain the triangular flag on the zero-dimensional shortcut as well. -/
@[expose] def WeightTwoCusps.Eisenstein.flaggedEmptyCuspBasis {V : Type*}
    [AddCommGroup V] [Module ℂ V] (_upper : Bool) (b : Module.Basis (Fin 0) ℂ V) := b

open UpperHalfPlane CongruenceSubgroup in
private theorem transferTrivial {N : ℕ} [NeZero N] {k : ℤ} {χ : (ZMod N)ˣ →* ℂˣ}
    (h : χ = 1) (f : cuspFormCharSpace k χ) :
    ((Eq.mpr (congrArg (fun ψ ↦ cuspFormCharSpace k ψ ≃ₗ[ℂ] CuspForm (Gamma0 N) k) h)
      (TauCeti.cuspFormCharSpaceOneEquiv N k) f) : ℍ → ℂ) = (f.val : ℍ → ℂ) := by
  subst χ
  exact TauCeti.coe_cuspFormCharSpaceOneEquiv_apply f

open UpperHalfPlane in
theorem WeightTwoCusps.Eisenstein.coe_cuspFormsTrivialEquiv (N : ℕ) [NeZero N] (k : ℤ) :
    ∀ f : cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N),
      (cuspFormsTrivialEquiv N k f : ℍ → ℂ) = (f.val : ℍ → ℂ) := by
  intro f
  exact transferTrivial (by ext; simp) f

open UpperHalfPlane in
theorem WeightTwoCusps.Eisenstein.coe_cuspFormsFullEquiv (k : ℤ)
    (f : cuspFormsWithCharacter k (1 : DirichletCharacter ℂ 1)) :
    (cuspFormsFullEquiv k f : ℍ → ℂ) = (f.val : ℍ → ℂ) :=
  coe_cuspFormsTrivialEquiv 1 k f

open UpperHalfPlane CongruenceSubgroup in
theorem WeightTwoCusps.Eisenstein.coe_mappedTrivialBasis {ι : Type} (N : ℕ) [NeZero N] (k : ℤ)
    (b : Module.Basis ι ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ N))) (i : ι) :
    (b.map (cuspFormsTrivialEquiv N k) i : ℍ → ℂ) = ((b i).val : ℍ → ℂ) := by
  rw [Module.Basis.map_apply, coe_cuspFormsTrivialEquiv]

open UpperHalfPlane in
theorem WeightTwoCusps.Eisenstein.coe_mappedFullBasis {ι : Type} (k : ℤ)
    (b : Module.Basis ι ℂ (cuspFormsWithCharacter k (1 : DirichletCharacter ℂ 1))) (i : ι) :
    (b.map (cuspFormsFullEquiv k) i : ℍ → ℂ) = ((b i).val : ℍ → ℂ) := by
  rw [Module.Basis.map_apply, coe_cuspFormsFullEquiv]

end

public meta section

open Lean Meta Elab

namespace WeightTwoCusps.Eisenstein.Tactic

simproc ↓ literalSelectedCoefficient
    ((CuspBasis.Search.selectedPrefix _ _ _ _ _ _ _)[_]) := fun e => do
  let_expr GetElem.getElem _ _ _ _ _ xs n bound := e | return .continue
  let_expr CuspBasis.Search.selectedPrefix level wt label last mode prefer j := xs
    | return .continue
  if mode.isConstOf ``Bool.false && (← getNatValue? n) == some 1 then
    if let some N ← getNatValue? level then
      if N ≠ 1 then
        let ne ← mkDecideProof (← mkAppM ``Ne #[level,toExpr 1])
        let proof := mkAppN (mkConst ``CuspBasis.Search.selectedPrefix_coeff_one)
          #[level, wt, label, j, prefer, last, ne, bound]
        return .visit { expr := (← inferType proof).appArg!, proof? := some proof }
  let some r ← CuspBasis.literalLevelOneEntry? e | return .continue
  return .done r

/-- Numerical simplification of a selected row shares the checked rational window
across queries. Generating the prefix lemma itself only needs theorem application. -/
simproc ↓ literalSelectedWindow
    (CuspBasis.Search.selectedPrefix _ _ _ _ _ _ _) := fun e => do
  let some r ← CuspBasis.checkedSelectedWindow? e | return .continue
  return .done r

simproc ↓ literalProductCoefficient
    ((CuspBasis.productWindow _ _ _ _ _ _)[_]) := fun e => do
  let some r ← CuspBasis.literalProductEntry? e | return .continue
  return .done r

simproc ↓ literalRationalCoefficient ((rationalWindow _ _ _)[_]) := fun e => do
  let_expr GetElem.getElem _ _ _ _ _ xs i _ := e | return .continue
  let_expr rationalWindow count f _ window := xs | return .continue
  let some n ← getNatValue? i | return .continue
  let some p ← getNatValue? count | return .continue
  unless n < p do return .continue
  let some (values, table) ← (observing? (rationalProductPrefix f (n + 1)) : MetaM _)
    | return .continue
  let some q := values[n]? | return .continue
  let value ← mkAppOptM ``Rat.cast #[some (mkConst ``Complex), none,
    some (Mathlib.Meta.NormNum.mkRawRatLit q)]
  let bound (size : Expr) := do mkDecideProof (← mkAppM ``LT.lt #[i, size])
  let coeff ← mkAppM ``coeff_of_prefix #[← table.getProof, i, ← bound (toExpr (n + 1))]
  let literal ← mkExpectedTypeHint (← mkEqRefl value) (← mkEq (← inferType coeff).appArg! value)
  let proof ← mkAppM ``rationalWindow_entry #[window, i, ← bound count, ← mkEqTrans coeff literal]
  return .done { expr := value, proof? := some proof }

/-- Rewrite an underlying form to a checked prefix table, or to another form
with a certified coefficient evaluator. Parameterized rules are supported. -/
initialize cuspBasisPrefixExtension : SimpExtension ←
  registerSimpAttr `cusp_basis_prefix "Certified coefficient prefix rules for cusp bases"

syntax (name := cusp_basis_prefix) "cusp_basis_prefix" : attr

private def formFunction (x : Expr) : MetaM Expr := do
  let target ← mkArrow (mkConst ``UpperHalfPlane) (mkConst ``Complex)
  if ← isDefEq (← inferType x) target then return x
  -- Standard character spaces are submodules of bundled cusp forms.
  if let some val ← observing? (mkAppM ``Subtype.val #[x]) then
    if ← isDefEq (← inferType val) target then return val
    if let some f ← coerceToFunction? val then
      if ← isDefEq (← inferType f) target then return f
  if let .some f ← coerce? x target then return f
  if let some f ← coerceToFunction? x then
    if ← isDefEq (← inferType f) target then return f
  throwError "cusp_basis_simps: cannot view an element of {← inferType x} as ℍ → ℂ"

private structure Constructor where
  applyLemma : Name
  basis : Expr
  hints : Option Expr
  mapped : Option Expr := none

private def Constructor.bundled (c : Constructor) : Bool :=
  c.applyLemma == ``characterCuspBasis_apply && c.mapped.isNone

private partial def productConstructor? (b : Expr) (hints : Option Expr := none) :
    MetaM (Option Constructor) := do
  checkSystem "cusp_basis_simps"
  if b.isAppOf ``hintedBasis then
    return ← productConstructor? b.appFn!.appArg! (some b.appArg!)
  if b.isAppOf ``Module.Basis.map &&
      (b.appArg!.isAppOf ``cuspFormsTrivialEquiv || b.appArg!.isAppOf ``cuspFormsFullEquiv) then
    let some c ← productConstructor? b.appFn!.appArg! hints | return none
    return some { c with mapped := some b }
  if b.isAppOf ``CuspBasis.Search.levelOneSelectedBasis then
    return some ⟨``CuspBasis.Search.levelOneSelectedBasis_apply, b, hints, none⟩
  if b.isAppOf ``CuspBasis.Search.basisOfSelection then
    return some ⟨``CuspBasis.Search.basisOfSelection_apply, b, hints, none⟩
  if b.isAppOf ``checkedProductBasis then return some ⟨``checkedProductBasis_apply, b, hints, none⟩
  if b.isAppOf ``CuspBasis.basisWithEntries then
    return some ⟨``CuspBasis.basisWithEntries_apply, b, hints, none⟩
  if b.isAppOf ``productBasisOfDualBound then return some ⟨``productBasisOfDualBound_apply, b, hints, none⟩
  if b.isAppOf ``productBasisOfDual then return some ⟨``productBasisOfDual_apply, b, hints, none⟩
  if b.isAppOf ``characterCuspBasis then return some ⟨``characterCuspBasis_apply, b, hints, none⟩
  if b.isAppOf ``Module.Basis.mk then return none
  if let .letE _ _ val body _ := b then
    return ← productConstructor? (body.instantiate1 val) hints
  if b.headBeta != b then return ← productConstructor? b.headBeta hints
  let some body ← unfoldDefinition? b (ignoreTransparency := true) | return none
  if body == b then return none
  productConstructor? body hints

private partial def vectorEntry (n : Expr) (v i : Expr) (j : Nat) : MetaM Expr := do
  checkSystem "cusp_basis_simps"
  let (elems, _, _) ← Matrix.matchVecConsPrefix n v
  if let some rhs := elems[j]? then return rhs
  if v.isLambda then return (mkApp v i).headBeta
  if let some body ← unfoldDefinition? v (ignoreTransparency := true) then
    if body != v then return ← vectorEntry n body i j
  return mkApp v i

private def constructorEntry (c : Constructor) (count i : Expr) (j : Nat) :
    MetaM (Expr × Expr) := do
  let args := c.basis.getAppArgs
  let proof := mkAppN (mkConst c.applyLemma) (args.push i)
  let rhs ← if c.applyLemma == ``CuspBasis.Search.levelOneSelectedBasis_apply ||
      c.applyLemma == ``CuspBasis.Search.basisOfSelection_apply then
      pure (← inferType proof).appArg!
    else do
      let trailing := if c.applyLemma == ``characterCuspBasis_apply then 4
        else if c.applyLemma == ``checkedProductBasis_apply then 10
        else if c.applyLemma == ``CuspBasis.basisWithEntries_apply then 3 else 6
      vectorEntry count args[args.size - trailing]! i j
  let some mapped := c.mapped | return (rhs, proof)
  let lemmaName := if mapped.appArg!.isAppOf ``cuspFormsFullEquiv then
    ``coe_mappedFullBasis else ``coe_mappedTrivialBasis
  let hmap := mkAppN (mkConst lemmaName) (#[← inferType i] ++ mapped.appArg!.getAppArgs ++
    #[mapped.appFn!.appArg!, i])
  if c.applyLemma != ``characterCuspBasis_apply then return (rhs, ← mkEqTrans hmap proof)
  withLocalDeclD `x (← inferType rhs) fun x => do
    let project ← mkLambdaFVars #[x] (← formFunction x)
    return (← formFunction rhs, ← mkEqTrans hmap (← mkCongrArg project proof))

/-- Reduce a basis element to its underlying explicit function, with a proof
that is independent of the degrees requested by a coefficient query. -/
def productEntry? (basis : Expr) (index : Nat) : MetaM (Option (Expr × Expr)) := do
  let some c ← productConstructor? basis | return none
  let type ← whnfD (← inferType basis)
  unless type.isAppOf ``Module.Basis do return none
  let fin := type.getAppArgs[0]!
  unless fin.isAppOf ``Fin do return none
  let some n ← getNatValue? (← whnf fin.appArg!) | return none
  if h : index < n then
    let i := toExpr (⟨index, h⟩ : Fin n)
    let (rhs, proof) ← constructorEntry c fin.appArg! i index
    unless c.bundled do return some (rhs, proof)
    withLocalDeclD `x (← inferType rhs) fun x => do
      let project ← mkLambdaFVars #[x] (← formFunction x)
      return some (← formFunction rhs, ← mkCongrArg project proof)
  else return none

private def declareLemma (name : Name) (ref : Syntax) (levels : List Name)
    (params : Array Expr) (lhs rhs proof : Expr) : MetaM Unit := do
  checkNotAlreadyDeclared name
  let type ← mkForallFVars params (← mkEq lhs rhs)
  let value ← mkLambdaFVars params proof
  addDecl <| .thmDecl {
    name, levelParams := levels
    type := ← instantiateMVars type
    value := ← instantiateMVars value }
  addDeclarationRangesFromSyntax name (← getRef) ref

private def lookupContext : MetaM Simp.Context := do
  let mut rules ← cuspBasisPrefixExtension.getTheorems
  for name in ← labelled `eisenstein_cache do
    rules ← rules.addConst name
  for ldecl in ← getLCtx do
    if let some (_, lhs, _) := ldecl.type.eq? then
      if lhs.isAppOf ``first_coeffs then
        rules ← rules.add (.fvar ldecl.fvarId) #[] ldecl.toExpr
  Simp.mkContext {} (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)

private def prefixProof (lhs : Expr) (ctx : Simp.Context) (hint : Option Expr)
    (evaluate : Expr → MetaM (List Rat × Simp.Result))
    (symbolic : Expr → MetaM Simp.Result) : MetaM Simp.Result := do
  match_expr lhs.appArg! with
  | CuspBasis.withVerifiedPrefix p _ xs proof =>
    if ← isDefEq lhs.appFn!.appArg! p then return { expr := xs, proof? := some proof }
  | _ => pure ()
  let (result, _) ← simp lhs ctx #[← Simp.getSimprocs]
  if result.expr.isAppOf ``first_coeffs then
    let f := result.expr.appArg!
    if hint.isNone && f.isAppOf ``productCombination then
      if let some window ← observing? (symbolic f) then
        return { window with proof? := some (← mkEqTrans (← result.getProof) (← window.getProof)) }
    let (_, table) ← try evaluate f
      catch e => throwError "cusp_basis_simps: could not certify 100 coefficients of{indentExpr f}\n\
        Supply an @[cusp_basis_prefix] theorem for this form.\n{e.toMessageData}"
    let checked ← match hint with
      | some values => do
        let some final ← checkRationalHint table values
          | throwError "cusp_basis_simps: the producer's 100 coefficients disagree with the proved product table"
        pure final
      | none => pure table
    return { checked with proof? := some (← mkEqTrans (← result.getProof) (← checked.getProof)) }
  return result

/-- Whether the cached rows were constructed with the triangular flag. -/
initialize upperCuspBases : TagDeclarationExtension ← mkTagDeclarationExtension

private def generate (src : Name) (ref : Syntax) : MetaM (Array Name) := do
  let info ← withoutExporting <| getConstInfo src
  forallTelescopeReducing info.type fun params type => do
    unless type.isAppOf ``Module.Basis do throwError "cusp_basis_simps: expected a finite basis"
    let indexType := type.getAppArgs[0]!
    unless indexType.isAppOfArity ``Fin 1 do throwError "cusp_basis_simps: expected a Fin index"
    let count := indexType.appArg!
    let some n ← getNatValue? (← whnf count)
      | throwError "cusp_basis_simps: expected a concrete basis dimension"
    let basis := mkAppN (mkConst src (info.levelParams.map mkLevelParam)) params
    if n == 0 then
      let body := (info.value?.map (fun v ↦ v.beta params)).getD basis
      if body.isAppOf ``flaggedEmptyCuspBasis && body.appFn!.appArg!.isConstOf ``Bool.true then
        modifyEnv (upperCuspBases.tag · src)
      return #[]
    let constructor ← productConstructor? basis
    if let some c := constructor then
      if c.basis.isAppOf ``checkedProductBasis then
        let args := c.basis.getAppArgs
        if ← isDefEq args[args.size - 4]! (toExpr true) then
          modifyEnv (upperCuspBases.tag · src)
    if constructor.isNone then
      unless (WeightTwoCusps.Tactic.etaSimpsAttribute.getParam? (← getEnv) src).isSome do
        WeightTwoCusps.Tactic.etaSimpsAttribute.attr.add src ref .global
    let take100 := mkApp (mkConst ``first_coeffs) (toExpr 100)
    let readPrefix : Expr → Expr → Nat → Option Expr → MetaM Simp.Result ←
      if let some c := constructor.filter (·.applyLemma == ``CuspBasis.Search.levelOneSelectedBasis_apply) then do
        pure fun _ i _ _ => do
          let proof := mkAppN (mkConst ``CuspBasis.levelOneForm_prefix)
            (c.basis.getAppArgs ++ #[i, toExpr 99])
          return { expr := (← inferType proof).appArg!, proof? := some proof }
      else if constructor.any (·.applyLemma == ``CuspBasis.Search.basisOfSelection_apply) then
        pure fun form _ _ _ => do
          let_expr CuspBasis.Search.BasisData.form data _ index := form | failure
          let proof := mkAppN (mkConst ``CuspBasis.Search.selectedData_first100)
            (data.getAppArgs.push index)
          return { expr := (← inferType proof).appArg!, proof? := some proof }
      else do
        let ctx ← lookupContext
        let evaluate ← productPrefixEvaluator 100
        let symbolic ← rationalWindowEvaluator 100
        pure fun g _ _ hint => prefixProof (mkApp take100 g) ctx hint evaluate symbolic
    let mut generated := #[]
    for j in [:n] do
      let i := if h : j < n then toExpr (⟨j, h⟩ : Fin n) else unreachable!
      let entry ← mkAppM ``DFunLike.coe #[basis, i]
      let name := src.appendAfter s!"_{j}"
      let (f, g, heq) ← match constructor with
        | some c => do
          let (rhs, proof) ← constructorEntry c count i j
          let lhs ← if c.bundled then pure entry else formFunction entry
          declareLemma name ref info.levelParams params lhs rhs proof
          addSimpTheorem simpExtension name true false .global 1000
          let proof := mkAppN (mkConst name (info.levelParams.map mkLevelParam)) params
          if !c.bundled then pure (lhs, rhs, proof)
          else
            withLocalDeclD `x (← inferType entry) fun x => do
              let project ← mkLambdaFVars #[x] (← formFunction x)
              pure (← formFunction entry, ← formFunction rhs, ← mkCongrArg project proof)
        | none => do
          let proof := mkAppN (mkConst name (info.levelParams.map mkLevelParam)) params
          let some (_, _, rhs) := (← inferType proof).eq? | unreachable!
          withLocalDeclD `x (← inferType entry) fun x => do
            let project ← mkLambdaFVars #[x] (← formFunction x)
            pure (← formFunction entry, ← formFunction rhs, ← mkCongrArg project proof)
      let prefixName := name.appendAfter "_first_coeffs"
      let hint ← (constructor.bind (·.hints)).mapM (fun v ↦ vectorEntry count v i j)
      let result ← readPrefix g i j hint
      let proof ← mkEqTrans (← mkCongrArg take100 heq) (← result.getProof)
      declareLemma prefixName ref info.levelParams params (mkApp take100 f) result.expr proof
      addSimpTheorem cuspBasisPrefixExtension prefixName true false .global 1000
      let cache ← ofExcept <| getAttributeImpl (← getEnv) `eisenstein_cache
      cache.add prefixName ref .global
      generated := generated.push name |>.push prefixName
    return generated

/-- Generate entry identities and register one checked 100-term prefix per entry. -/
syntax (name := cusp_basis_simps) "cusp_basis_simps" : attr

initialize cuspBasisSimpsAttribute : ParametricAttribute (Array Name) ←
  registerParametricAttribute {
    name := `cusp_basis_simps
    descr := "Generate finite cusp basis entry and prefix lemmas"
    applicationTime := .afterCompilation
    getParam := fun src ref => MetaM.run' (generate src ref) }

initialize Mathlib.Tactic.registerGeneratingAttr `cusp_basis_simps fun src ref kind => do
  cuspBasisSimpsAttribute.attr.add src ref kind
  return (cuspBasisSimpsAttribute.getParam? (← getEnv) src).get!

end WeightTwoCusps.Eisenstein.Tactic
