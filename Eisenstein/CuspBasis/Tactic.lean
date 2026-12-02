module

public import Eisenstein.CuspBasis.Integral
public import Eisenstein.CuspBasis.Simps
public import Eisenstein.CuspBasis.Triangular
public import Eisenstein.CuspBasis.CuspConstants
public import Eisenstein.CuspBasis.MembershipAttribute
public import Eisenstein.CuspBasis.FieldConstruction
public import Dimension.Character.General
public meta import Eisenstein.CuspBasis.Producer
public meta import Mathlib.Tactic.IntervalCases

/-! # Generate and certify an Eisenstein product basis for the goal space -/

public meta section
open Lean Elab Tactic Meta UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

initialize registerTraceClass `cusp_basis.timing

private def timeStage {α : Type} (stage : String) (act : TacticM α) : TacticM α := do
  unless ← isTracingEnabledFor `cusp_basis.timing do return ← act
  let start ← IO.monoMsNow
  try act finally
    trace[cusp_basis.timing] "{stage}: {(← IO.monoMsNow) - start} ms"

scoped elab "cusp_basis_time " stage:str " => " ts:tacticSeq : tactic =>
  timeStage stage.getString (evalTactic ts)

private def scalar (m : Nat) (s : Scalar) : TacticM Term := do
  let coeffs ← s.coeffs.mapM fun r ↦ do
    let x ← intLit r.num
    if r.den == 1 then pure x else `(($x / $(num r.den)))
  match coeffs with
  | #[] => `(0)
  | #[x] => pure x
  | _ => `(cyclotomicValue $(num m) [$coeffs,*])

private def factorTerm (r : Response) (f : Factor) : TacticM Term := do
  `(productFactor $(num f.weight) $(← charTerm r f.alpha) $(← charTerm r f.beta) $(num f.dilation))

private def goalHead (e : Expr) (name : Name) : MetaM (Option Expr) := do
  let mut e := e
  repeat
    if let some found := e.find? (·.isAppOf name) then return some found
    let some body ← unfoldDefinition? e | return none
    e := body
    checkSystem "cusp_basis"

private def coefficientProof : TacticM (TSyntax `tactic) :=
  `(tactic| eisenstein_product_coeff [characterOfExponents_apply_table, stdAddChar_two,
    stdAddChar_six_relation, List.getD, ZMod.val_natCast, ZMod.val_ofNat])

/-- Reuse a membership proof for a definitionally equal catalogue expression. -/
elab "cusp_basis_registered_member" : tactic => withMainContext do
  let target ← getMainTarget
  for name in ← labelled `cusp_basis_membership do
    let proof ← mkConstWithFreshMVarLevels name
    if ← withTransparency .default (isDefEq (← inferType proof) target) then
      (← getMainGoal).assign proof
      replaceMainGoal []
      return
  failure

elab "cusp_basis_check_prefix" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← goal.getType).eq? | failure
  let_expr first_coeffs p f := lhs | failure
  let some n ← getNatValue? p | failure
  let (_,tab) ← Tactic.rationalProductPrefix f n
  let some cert ← Tactic.checkRationalHint tab rhs
    | throwError "cusp_basis: product expansion disagrees with the external coefficient table"
  goal.assign (← cert.getProof)
  replaceMainGoal []

/-- Check the single exceptional coefficient in the all-degree integrality
argument using the same rational model as the Fourier minor. -/
elab "cusp_basis_factor_constant" : tactic => withMainContext do
  let goal ← getMainTarget
  let some q := goal.find? (·.isAppOf ``qExpansion) | failure
  let (values, pf) ← Tactic.rationalFactorPrefix q.appArg! 1
  let [v] := values | failure
  let c ← scalar 1 ⟨#[v]⟩
  let hint ← elabTerm (← `(([$c] : List ℂ))) none
  let some cert ← Tactic.checkRationalHint pf hint | failure
  let h ← Lean.Elab.Term.exprToSyntax (← cert.getProof)
  evalTactic (← `(tactic| (rw [coeff_of_prefix $h 0 (by decide)]; norm_num)))

private def cleared (r : Response) (f : Factor) (den constant : String) : TacticM Term := do
  let some d := den.toNat? | throwError "cusp_basis: invalid factor denominator"
  let some c := constant.toInt? | throwError "cusp_basis: invalid constant numerator"
  let α ← charTerm r f.alpha
  let β ← charTerm r f.beta
  let h0 ← `(by
    refine ⟨$(← intLit c), ?_⟩
    change ((_ : ℤ) : ℂ) = _
    cusp_basis_factor_constant)
  if f.weight == 2 && f.alpha.1 == 1 && f.beta.1 == 1 then
    return ← `(clearsCorrected $α $β $(num f.dilation) $(num d) $h0)
  let integral ← `(by first | exact principalIntegral | exact quadraticIntegral _ _ _)
  `(clearsFactor $(num f.weight) $(num f.dilation) $α $β $(num d) $integral $integral $h0
    (by decide) (by simp only [MulChar.one_apply isUnit_one.neg, characterOfExponents_apply_table,
      stdAddChar_two] <;> norm_num [List.getD]))

private def integerColumn (r : Response) (j : Nat) : TacticM Term := do
  let some ms := r.integral_multipliers[j]? | throwError "cusp_basis: missing integral multipliers"
  let mut proofs : Array Term := #[]
  for (idx,z) in ms do
    let i := idx-1
    let some p := r.products[i]? | throwError "cusp_basis: invalid product index"
    let some (l,h) := r.factor_denominators[i]? | throwError "cusp_basis: missing factor denominators"
    let some (cl,ch) := r.factor_constant_numerators[i]? | throwError "cusp_basis: missing factor constants"
    let some m := z.toInt? | throwError "cusp_basis: invalid integral multiplier"
    let some (_,s) := r.coordinates[j]!.find? (·.1 == idx) | throwError "cusp_basis: wrong multiplier index"
    proofs := proofs.push (← `(clearsProduct $(num r.weight) _ _ $(← intLit m)
      $(← scalar r.field_order s) _ _ (analyticAt_cuspFunction_productFactor ..)
      (analyticAt_cuspFunction_productFactor ..) $(← cleared r p.left l cl)
      $(← cleared r p.right h ch) (by norm_num)))
  let mut parts ← `(True.intro)
  for p in proofs.reverse do parts ← `(And.intro $p $parts)
  `(by
    apply integralCombination
    · eisenstein_product_members
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Prod.fst, Prod.snd]
      exact $parts)

def dimensionTac : TacticM (TSyntax `tactic) :=
  `(tactic| first
    | assumption
    | exact Nat.le_of_eq (by eisenstein_dimension)
    | eisenstein_dimension_bound
    | exact (CharacterDimension.finrank_eq_cuspDim (CharacterKernel.trivial _) _ (by decide)).trans_le
        (by decide +kernel)
    | exact (CharacterDimension.finrank_eq_cuspDim (CharacterKernel.ofExponents _) _ (by decide)).trans_le
        (by decide +kernel)
    | exact Nat.le_of_eq (finrank_cuspFormsWithCharacter_of_parity (by
        simp only [MulChar.one_apply isUnit_one.neg] <;> norm_num)))

/-- The target character and its certified identification with the one used by PARI. -/
structure SpaceRequest where
  data : Response
  target : Term
  canonical : Term
  equality : Option Term

/-- Rewrite only proof obligations, so entry and prefix lemmas still see a
basis constructor in the original space. A local certificate can use either character. -/
def SpaceRequest.atCharacter (s : SpaceRequest) (proof : TSyntax `tactic) :
    TacticM (TSyntax `tactic) := do
  let some h := s.equality | return proof
  `(tactic| first | (rw [$h:term] <;> $proof:tactic) | $proof:tactic)

/-- Generate all terms from a single, typed producer response. Lean checks
membership, each entry of the minor, the upper bound, and requested properties. -/
def generate (s : SpaceRequest) (upper integral : Bool)
    (membership : Option (TSyntax `Lean.Parser.Tactic.tacticSeq)) : TacticM Unit := do
  let r := s.data
  let χ := s.target
  let w := num r.weight
  let d := num r.dimension
  let nonreal := r.characters.any (fun c ↦ c.order > 2) ||
    r.coordinates.any (fun col ↦ col.any (fun (_,a) ↦ a.coeffs.size > 1))
  let field ← if nonreal then
      some <$> timeStage "cyclotomic tables and square witnesses"
        (Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| fieldVectors r membership.isNone)
    else pure none
  let value := if nonreal then fieldValue r.field_order else scalar r.field_order
  let products ← r.products.mapM fun p ↦ do
    unless p.left.weight + p.right.weight == r.weight do throwError "cusp_basis: incorrect product weight"
    `(productColumn $w 1 $(← factorTerm r p.left) $(← factorTerm r p.right))
  let vs ← if let some result := field then pure result.forms else r.coordinates.mapM fun col ↦ do
    let ts ← col.mapM fun (i,s) ↦ do
      let some p := products[i-1]? | throwError "cusp_basis: product index out of range"
      if i == 0 then throwError "cusp_basis: product indices start at one"
      `(($(← scalar r.field_order s), $p))
    `(productCombination [$ts,*])
  let rowEntries := r.pivot_rows.map num
  let rows ← `((![$rowEntries,*] : Fin $d → ℕ))
  let prefixes ← r.prefixes.mapM fun row ↦ do
    let es ← row.mapM (scalar r.field_order)
    `([$es,*])
  let v ← `((![$vs,*] : Fin $d → UpperHalfPlane → ℂ))
  let intg := if integral then mkIdent ``true else mkIdent ``false
  let coeff ← coefficientProof
  let member ← match membership with
    | some userTac => `(tactic| ($userTac:tacticSeq))
    | none => `(tactic| first
      | cusp_basis_registered_member
      | cusp_basis_member
      | exact memberAtLevelOne _ (by assumption) (by first | assumption | $coeff:tactic)
      | fail "cusp_basis: missing a cuspidal membership proof for the generated product sum; supply (membership := ...)")
  let member ← s.atCharacter member
  let mut memberFacts : Array (TSyntax `tactic) := #[]
  if let some result := field then
    for h : i in [:result.members.size] do
      let name := mkIdent (Name.mkSimple s!"cuspBasisSquareMember_{i}")
      memberFacts := memberFacts.push (← `(tactic| have $name := $(result.members[i])))
  if r.conrey != 1 && r.dimension > 1 && membership.isNone && field.isNone then
    for h : i in [:products.size] do
      let p := r.products[i]!
      if p.left.weight ≥ 3 && p.right.weight ≥ 3 then
        let name := mkIdent (Name.mkSimple s!"cuspBasisMember_{i}")
        memberFacts := memberFacts.push (← `(tactic| try
          have $name : ∃ f : cuspFormsWithCharacter $w $(s.canonical),
              (f.val : UpperHalfPlane → ℂ) = $(products[i]) := by cusp_disjoint_column))
  -- Reuse each Fourier fact for triangularity, the dual identity and the constant term.
  let mut facts : Array (TSyntax `tactic) := #[]
  for h : j in [:vs.size] do
    let fj := vs[j]
    let piv := r.pivot_rows[j]!
    let indices := if upper then List.range (piv + 1) else (0 :: r.pivot_rows.toList).eraseDups
    let precision := if upper then piv + 1 else min 100 (1 + indices.foldl max 0)
    let atDegree (n : Nat) : Scalar :=
      if let some x := (r.prefixes[j]!)[n]? then x
      else if let some i := r.pivot_rows.idxOf? n then (r.pivot_coeffs[i]!)[j]!
      else ⟨#[]⟩
    let tab := mkIdent (Name.mkSimple s!"cuspBasisPrefix_{j}")
    if let some result := field then
      facts := facts.push (← `(tactic| have $tab := $(result.tables[j]!)))
    else
      -- Echelon columns supply every missing entry up to their pivot.
      let ss ← (Array.range precision).mapM (fun n ↦ scalar r.field_order (atDegree n))
      facts := facts.push (← `(tactic| have $tab : first_coeffs $(num precision) $fj = [$ss,*] := by
        cusp_basis_check_prefix))
    let mut below ← `(beforeFirstDegree $fj)
    for n in indices do
      let s := atDegree n
      let name := mkIdent (Name.mkSimple s!"cuspBasisCoeff_{j}_{n}")
      let pn := num n
      let byCoeff ← if nonreal || n < precision then
        `(tactic| exact coeff_of_prefix $tab $pn (by decide))
        else pure coeff
      facts := facts.push (← `(tactic| have $name : (qExpansion 1 $fj).coeff $pn =
        $(← value s) := by $byCoeff:tactic))
      if upper && n < piv then below ← `(beforeNextDegree $below $name)
      if upper && n == piv then
        let nonzero := mkIdent (Name.mkSimple s!"cuspBasisPivot_{j}_ne_zero")
        facts := facts.push (← `(tactic| have $nonzero : (qExpansion 1 $fj).coeff $pn ≠ 0 := by
          rw [$name:term]; norm_num [Poly.val_cons, Poly.val_nil]))
        let earlier := mkIdent (Name.mkSimple s!"cuspBasisBeforePivot_{j}")
        facts := facts.push (← `(tactic| have $earlier : ∀ n < $pn, (qExpansion 1 $fj).coeff n = 0 :=
          $below))
  let ht ← if upper then `(tactic| (
      constructor
      · decide +kernel
      · intro i
        fin_cases i <;> constructor <;> assumption))
    else `(tactic| exact True.intro)
  let hi ← if integral then do
      let mut columns : Array (TSyntax `tactic) := #[]
      for h : j in [:vs.size] do
        let hp ← integerColumn r j
        columns := columns.push (← `(tactic| refine Fin.cases ($hp : HasIntegralExpansion $(vs[j])) ?_))
      `(tactic| (
        $columns:tactic*
        exact fun i ↦ i.elim0))
    else `(tactic| exact True.intro)
  let construct ← if upper then
      `(tactic| refine hintedBasis (upperProductBasis (w := $w) $χ $v $rows ?_ ?_ $intg ?_ ?_)
        ![$prefixes,*])
    else do
      let matrixTerm (entries : Array (Array Scalar)) := do
        if nonreal then
          let polys ← fieldMatrix r.dimension entries
          return ← `((fun i j ↦ cyclotomicValue $(num r.field_order) ($polys i j) :
            Matrix (Fin $d) (Fin $d) ℂ))
        let rs ← entries.mapM fun row ↦ do
          let es ← row.mapM value
          `(![$es,*])
        `((![$rs,*] : Matrix (Fin $d) (Fin $d) ℂ))
      let dual ← matrixTerm r.pivot_inverse
      let minor ← matrixTerm r.pivot_coeffs
      let check ← if let some result := field then
          `(tactic| exact $(← fieldDual r result.root) _ _)
        else `(tactic| (fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, Matrix.one_apply]))
      `(tactic| (
        refine hintedBasis (checkedProductBasis (w := $w) $χ $v $rows $dual ?_ ?minor ?_ false $intg ?_ ?_)
          ![$prefixes,*]
        case minor =>
          have entries : ∀ t j : Fin $d, (qExpansion 1 ($v j)).coeff ($rows t) = $minor t j := by
            intro t j
            fin_cases t <;> fin_cases j <;> assumption
          simp_rw [entries]
          intro i j
          $check:tactic))
  let timing ← isTracingEnabledFor `cusp_basis.timing
  let timed (stage : String) (t : TSyntax `tactic) : TacticM (TSyntax `tactic) := do
    if !timing then return t
    `(tactic| cusp_basis_time $(Syntax.mkStrLit stage) => $t:tactic)
  let group (stage : String) (ts : Array (TSyntax `tactic)) := do
    if ts.isEmpty || !timing then return ts
    return #[← timed stage (← `(tactic| ($ts:tactic*)))]
  let setup := (← group "membership witnesses" memberFacts) ++
    (← group "Fourier and pivot facts" facts)
  let construct ← timed "basis constructor and minor" construct
  let member ← timed "cuspidal membership" (← `(tactic| first
    | assumption | (intro j; fin_cases j <;> first | assumption | $member:tactic)))
  let dimension ← timed "dimension bound" (← s.atCharacter (← dimensionTac))
  let triangular ← timed "triangularity" ht
  let integrality ← timed "integrality" hi
  Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| evalTactic (← `(tactic| (
    classical
    $setup:tactic*
    $construct:tactic
    · $member:tactic
    · $dimension:tactic
    · $triangular:tactic
    · $integrality:tactic)))

declare_syntax_cat cuspBasisFlag
syntax "+upper_triangular" : cuspBasisFlag
syntax "+integral" : cuspBasisFlag

/-- Read the conventional Conrey name, looking through reducible aliases one
definition at a time so the intermediate named character stays recognizable. -/
private partial def namedLabel? (N : Nat) (x : Expr) : MetaM (Option Nat) := do
  checkSystem "cusp_basis character identification"
  let x := x.consumeMData.headBeta
  if let .const (.str (.str (.str _ level) tag) "character") _ := x.getAppFn then
    if level == s!"Level{N}" && tag.startsWith "Char" then
      if let some a := (tag.dropPrefix "Char").toString.toNat? then return some a
  if let .letE _ _ v b _ := x then return ← namedLabel? N (b.instantiate1 v)
  let some body ← withReducible (unfoldDefinition? x) | return none
  if body == x then return none
  namedLabel? N body

private def inferLabel? (N : Nat) (χ principal : Expr) : MetaM (Option Nat) := do
  let read (x : Expr) := do
    if ← isDefEq x principal then return some 1
    namedLabel? N x
  if let some label ← read χ then return some label
  for h in ← getLCtx do
    let some (_, lhs, rhs) := h.type.eq? | continue
    if ← isDefEq χ lhs then
      if let some label ← read rhs then return some label
    if ← isDefEq χ rhs then
      if let some label ← read lhs then return some label
  return none

/-- Recover the parameters by unification with the analytic character space.
This also accepts aliases for the submodule or its carrier. -/
def requestForSpace (space : Expr) (d : Option Nat) (upper integral : Bool)
    (label : Option Nat := none) : TacticM SpaceRequest := do
  let Nvar ← mkFreshExprMVar (mkConst ``Nat)
  let weight ← mkFreshExprMVar (mkConst ``Int)
  let character ← mkFreshExprMVar (← mkAppM ``DirichletCharacter #[mkConst ``Complex,Nvar])
  let submodule ← mkAppM ``cuspFormsWithCharacter #[weight,character]
  let carrier ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[submodule]]
  unless ← isDefEq space carrier do
    throwError "cusp_basis: expected a character cusp space or a reducible alias, found {space}"
  let some N ← getNatValue? (← whnf (← instantiateMVars Nvar))
    | throwError "cusp_basis: expected a numeric level"
  let weight ← instantiateMVars weight
  let reduced ← whnf weight
  let some k ← (OptionT.mk (getIntValue? weight) <|> (do
    let_expr Int.ofNat n := reduced | failure
    return Int.ofNat (← OptionT.mk (getNatValue? n)))).run
    | throwError "cusp_basis: expected a numeric weight, found {weight}"
  if k < 2 then throwError "cusp_basis: the product search requires weight at least two"
  let character ← instantiateMVars character
  let χ ← Lean.Elab.Term.exprToSyntax character
  let a ← match label with
    | some n => pure n
    | none => do
      let principal ← elabTerm (← `((1 : DirichletCharacter ℂ $(num N)))) none
      let some a ← inferLabel? N character principal
        | throwError "cusp_basis: specify (conrey := a) for this character"
      pure a
  let result ← timeStage "PARI request and decoding" (request N k.toNat a d upper integral)
  let canonical ← charTerm result (N,a)
  let producerChar ← elabTerm canonical none
  if ← isDefEq character producerChar then return ⟨result, χ, canonical, none⟩
  let forward ← mkEq character producerChar
  let reverse ← mkEq producerChar character
  for h in ← getLCtx do
    if ← isDefEq h.type forward then
      return ⟨result, χ, canonical, some (← Lean.Elab.Term.exprToSyntax h.toExpr)⟩
    if ← isDefEq h.type reverse then
      return ⟨result, χ, canonical, some (← Lean.Elab.Term.exprToSyntax (← mkEqSymm h.toExpr))⟩
  throwError "cusp_basis: the requested character could not be identified with Conrey {a} at level {N}; provide an equality to the exponent-table character"

/-- Search for a product basis. An optional Conrey label identifies a target
presented under another name. `(membership := ...)` supplies an analytic
membership proof per generated vector. -/
syntax (name := cuspBasisTac) "cusp_basis" cuspBasisFlag*
  (atomic("(" "conrey" ":=") num ")")? (atomic("(" "membership" ":=") tacticSeq ")")? : tactic

open scoped MatrixGroups in
elab_rules : tactic
  | `(tactic| cusp_basis $flags* $[(conrey := $label:num)]? $[(membership := $mem:tacticSeq)]?) =>
    withMainContext do
      let goal ← getMainTarget
      let some basis ← goalHead goal ``Module.Basis | throwError "cusp_basis: expected a Module.Basis goal"
      let args := basis.getAppArgs
      let some fin ← goalHead args[0]! ``Fin | throwError "cusp_basis: expected a Fin index"
      let some d ← getNatValue? (← whnf fin.appArg!) | throwError "cusp_basis: expected a concrete dimension"
      let upper := flags.any (fun f ↦ f.raw[0].getAtomVal == "+upper_triangular")
      if d == 0 then
        let flag ← if upper then `(true) else `(false)
        if ← tryTactic (evalTactic (← `(tactic| exact flaggedEmptyCuspBasis $flag (basisOfFinrankZero (by first
            | assumption | eisenstein_dimension | (apply Nat.eq_zero_of_le_zero; $(← dimensionTac))))))) then return
      let integral := flags.any (fun f ↦ f.raw[0].getAtomVal == "+integral")
      let space ← whnfD args[2]!
      if space.isAppOf ``CuspForm then
        let group := space.appFn!.appArg!
        let level ← mkFreshExprMVar (mkConst ``Nat)
        let gamma0 ← elabTerm (← `(fun N : ℕ ↦
          (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)))) none
        let equiv ← if ← isDefEq group (gamma0.beta #[level]) then do
          let N ← Lean.Elab.Term.exprToSyntax (← instantiateMVars level)
          `(cuspFormsTrivialEquiv $N _)
        else if ← isDefEq group (← elabTerm (← `(𝒮ℒ)) none) then
          `(cuspFormsFullEquiv _)
        else throwError "cusp_basis: expected Gamma0 or the full modular group, found {group}"
        evalTactic (← `(tactic| exact Module.Basis.map (by
          cusp_basis $flags* $[(conrey := $label)]? $[(membership := $mem)]?) $equiv))
        return
      let s ← requestForSpace args[2]! d upper integral (label.map (·.getNat))
      generate s upper integral mem

/-- Transport an on-demand basis along a supplied linear equivalence. -/
macro "cusp_basis" flags:cuspBasisFlag* " via " e:term : tactic =>
  `(tactic| exact Module.Basis.map (by cusp_basis $flags*) $e)

end WeightTwoCusps.Eisenstein.CuspBasis
