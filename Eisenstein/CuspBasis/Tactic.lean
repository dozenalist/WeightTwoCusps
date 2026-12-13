module

public import Eisenstein.CuspBasis.Integral
public import Eisenstein.CuspBasis.Simps
public import Eisenstein.CuspBasis.Triangular
public import Eisenstein.CuspBasis.CuspConstants
public import Eisenstein.CuspBasis.MembershipAttribute
public import Eisenstein.CuspBasis.FieldConstruction
public import Eisenstein.CuspBasis.HexInverse
public import Eisenstein.CuspBasis.Search.CertifiedOutput
public import Eisenstein.CuspBasis.Search.Complete
public import Eisenstein.CuspBasis.Search.ConreyPairing
public import WeightTwoCusps.Tactic.CuspBasis
public import Dimension.Character.General
public meta import Dimension.Character.Specializations
public meta import Eisenstein.CuspBasis.Producer
public import Eisenstein.CuspBasis.Search.LevelOneOutput
public meta import Mathlib.Tactic.IntervalCases

/-! # Generate and certify an Eisenstein product basis for the goal space -/

public meta section
open Lean Elab Tactic Meta UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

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
    | throwError "cusp_basis: product expansion disagrees with the search prefix"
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
    if p.right == Factor.unit then
      proofs := proofs.push (← `(clearsSingle _ $(← intLit m) $(← scalar r.field_order s) _
        $(← cleared r p.left l cl) (by norm_num)))
      continue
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

/-- The target character and its certified identification with the native search character. -/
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

private def hasNonrealCoefficients (r : Response) : Bool :=
  r.characters.any (·.order > 2) ||
    r.coordinates.any (fun col ↦ col.any (fun (_, a) ↦ a.coeffs.size > 1))

/-- Build a dependent finite family from entries in index order. -/
private def finProof (entries : Array Term) : TacticM Term := do
  let mut tail ← `(fun i ↦ Fin.elim0 i)
  for entry in entries.reverse do tail ← `(Fin.cases $entry $tail)
  return tail

/-- Generate all terms from a single, typed producer response. Lean checks
membership, each entry of the minor, the upper bound, and requested properties. -/
private def generateBasis (s : SpaceRequest) (upper integral : Bool)
    (membership : Option (TSyntax `Lean.Parser.Tactic.tacticSeq)) (splitWitness : Bool) :
    TacticM Unit := do
  let r := s.data
  let χ := s.target
  let w := num r.weight
  let d := num r.dimension
  -- Prove the dimension before the Fourier windows enter the local context.
  let dimension ← timeStage "dimension bound" do
    let kernel ← if r.conrey == 1 then `(CharacterKernel.trivial _)
      else `(CharacterKernel.ofExponents _)
    let fallback ← dimensionTac
    let dimTac ← s.atCharacter (← `(tactic| first
      | assumption
      | exact (CharacterDimension.finrank_eq_cuspDim $kernel $w (by decide)).trans_le
          (by decide +kernel)
      | $fallback:tactic))
    let type ← elabTerm (← `(Module.finrank ℂ (cuspFormsWithCharacter ($w : ℤ) $χ) ≤ $d)) none
    let proof ← elabTerm (← `(by $dimTac:tactic)) (some type)
    let bound ← Lean.Elab.Term.exprToSyntax (← mkAuxTheorem type proof)
    `(tactic| exact $bound)
  let nonreal := hasNonrealCoefficients r
  let field ← if nonreal || splitWitness then
      let request := if nonreal then r else
        { r with count := 0, prefixes := Array.replicate r.dimension #[] }
      some <$> timeStage "cyclotomic tables and split Hecke witnesses"
        (Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| fieldVectors request membership.isNone
          (deferWindow := nonreal && !upper && !integral))
    else pure none
  let fieldTables := field.filter (fun _ ↦ nonreal)
  let value := if nonreal then fieldValue r.field_order else scalar r.field_order
  let products ← r.products.mapM fun p ↦ do
    unless p.left.weight + p.right.weight == r.weight do throwError "cusp_basis: incorrect product weight"
    if p.right == Factor.unit then return ← factorTerm r p.left
    `(productColumn $w 1 $(← factorTerm r p.left) $(← factorTerm r p.right))
  let vs ← if let some result := fieldTables then pure result.forms else r.coordinates.mapM fun col ↦ do
    let ts ← col.mapM fun (i,s) ↦ do
      let some p := products[i-1]? | throwError "cusp_basis: product index out of range"
      if i == 0 then throwError "cusp_basis: product indices start at one"
      `(($(← scalar r.field_order s), $p))
    `(productCombination [$ts,*])
  let rowEntries := r.pivot_rows.map num
  let rows ← `((![$rowEntries,*] : Fin $d → ℕ))
  let prefixes ← if let some result := fieldTables then pure result.prefixes else r.prefixes.mapM fun row ↦ do
    let cast ← elabTerm (← `((Rat.cast : ℚ → ℂ))) none
    let values ← mkListLit (mkConst ``Rat) (row.toList.map fun s ↦
      Mathlib.Meta.NormNum.mkRawRatLit (s.coeffs[0]?.getD 0))
    Lean.Elab.Term.exprToSyntax (← mkAppM ``List.map #[cast, values])
  let intg := if integral then mkIdent ``true else mkIdent ``false
  let coeff ← coefficientProof
  let member ← match membership with
    | some userTac => `(tactic| ($userTac:tacticSeq))
    | none => `(tactic| first
      | assumption
      | cusp_basis_registered_member
      | cusp_basis_member
      | exact memberAtLevelOne _ (by assumption) (by first | assumption | $coeff:tactic)
      | fail "cusp_basis: missing a cuspidal membership proof for the generated product sum; supply (membership := ...)")
  let mut memberFacts : Array (TSyntax `tactic) := #[]
  let fullLevel := r.level == 1 && membership.isNone && field.isNone
  if fullLevel then
    for h : i in [:products.size] do
      let name := mkIdent (Name.mkSimple s!"cuspBasisModular_{i}")
      memberFacts := memberFacts.push (← `(tactic| have $name :
        IsLevelModular 1 $w $(products[i]) := by eisenstein_product_modular []))
  let member ← s.atCharacter member
  if let some result := field then
    for h : i in [:result.members.size] do
      let name := mkIdent (Name.mkSimple s!"cuspBasisMember_{i}")
      if nonreal then
        memberFacts := memberFacts.push (← `(tactic| have $name := $(result.members[i])))
      else
        memberFacts := memberFacts.push (← `(tactic| have $name :
          ∃ f : cuspFormsWithCharacter $w $(s.canonical), (f.val : UpperHalfPlane → ℂ) = $(vs[i]!) := by
            have hm := $(result.members[i])
            norm_num [Tactic.cyclotomicValue_singleton, Poly.val_nil] at hm ⊢
            exact hm))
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
  let minorPrecision := min 100 (1 + r.pivot_rows.foldl max 0)
  let weights := r.products.toList.flatMap fun p ↦ [p.left, p.right]
  let principal := (weights.filter fun f ↦ f.alpha.1 == 1 && f.beta.1 == 1).map (·.weight)
  let maxWeight := if !upper && !nonreal && principal.eraseDups.length > 1 then principal.max? else none
  let evaluate ← Tactic.productPrefixEvaluatorWith minorPrecision maxWeight
  for h : j in [:vs.size] do
    let fj := vs[j]
    let piv := r.pivot_rows[j]!
    let indices := if upper then List.range (piv + 1) else (0 :: r.pivot_rows.toList).eraseDups
    let precision := if upper then piv + 1 else minorPrecision
    let atDegree (n : Nat) : Scalar :=
      if let some x := (r.prefixes[j]!)[n]? then x
      else if let some i := r.pivot_rows.idxOf? n then (r.pivot_coeffs[i]!)[j]!
      else ⟨#[]⟩
    let tab := mkIdent (Name.mkSimple s!"cuspBasisPrefix_{j}")
    if let some result := fieldTables then
      facts := facts.push (← `(tactic| have $tab := $(result.tables[j]!)))
    else if !upper then
      let f ← elabTerm fj none
      let (_, checked) ← timeStage "rational Fourier prefix" (evaluate f)
      let ss ← (Array.range precision).mapM (fun n ↦ scalar r.field_order (atDegree n))
      let hint ← elabTerm (← `(([$ss,*] : List ℂ))) none
      let some cert ← Tactic.checkRationalHint checked hint
        | throwError "cusp_basis: incorrect rational Fourier prefix"
      let h ← Lean.Elab.Term.exprToSyntax (← cert.getProof)
      facts := facts.push (← `(tactic| have $tab := $h))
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
      let mut rhs ← value s
      let mut proof := byCoeff
      if !upper && !nonreal && r.pivot_rows.contains n then
        let original := rhs
        rhs ← fieldValue 1 s
        proof ← `(tactic| exact Eq.trans (b := $original) (by $byCoeff:tactic)
          (by norm_num [Tactic.cyclotomicValue_singleton, Poly.val_nil]))
      facts := facts.push (← `(tactic| have $name : (qExpansion 1 $fj).coeff $pn =
        $rhs := by $proof:tactic))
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
  let v ← `((![$vs,*] : Fin $d → UpperHalfPlane → ℂ))
  let construct ← if upper then
      `(tactic| refine hintedBasis (upperProductBasis (w := $w) $χ $v $rows ?_ ?_ $intg ?_ ?_)
        ![$prefixes,*])
    else do
      let (dual, minor, identity) ← timeStage "Hex inverse and exact identity"
        (hexMinorCertificate r (fieldTables.map (·.root)))
      let entries ← finProof (← r.pivot_rows.mapM fun n ↦ finProof
        ((Array.range r.dimension).map fun j ↦ mkIdent (Name.mkSimple s!"cuspBasisCoeff_{j}_{n}")))
      let basis ← `(checkedProductBasis (w := $w) $χ $v $rows $dual ?_ ?minor ?_ false $intg ?_ ?_)
      let basis ← if r.count == 100 && !nonreal || integral then `(hintedBasis $basis ![$prefixes,*])
        else pure basis
      `(tactic| (
        refine $basis
        case minor =>
          have entries : ∀ t j : Fin $d, (qExpansion 1 ($v j)).coeff ($rows t) = $minor t j :=
            $entries
          exact dualOfMinorEntries $dual $minor _ entries $identity))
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
  let memberships ← finProof (← (Array.range vs.size).mapM fun j ↦ do
    let f := vs[j]!
    if fullLevel then
      let zero := mkIdent (Name.mkSimple s!"cuspBasisCoeff_{j}_0")
      let mut parts ← `(True.intro)
      for (id, _) in r.coordinates[j]!.reverse do
        let modular := mkIdent (Name.mkSimple s!"cuspBasisModular_{id-1}")
        parts ← `(And.intro $modular $parts)
      return ← `(memberAtLevelOne $χ (F := $f) (by
        apply isLevelModular_combination
        simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, Prod.snd]
        exact $parts) $zero)
    `((by first | assumption | $member:tactic :
      ∃ g : cuspFormsWithCharacter $w $χ, (g.val : UpperHalfPlane → ℂ) = $f)))
  let member ← timed "cuspidal membership" (← `(tactic| first | assumption | exact $memberships))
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

/-- Use the inexpensive cusp-constant proofs when they apply. Split Hecke differences
also certify sums whose individual factors have overlapping cusp support. -/
def generate (s : SpaceRequest) (upper integral : Bool)
    (membership : Option (TSyntax `Lean.Parser.Tactic.tacticSeq)) : TacticM Unit := do
  if hasNonrealCoefficients s.data then
    -- The dimension proof reduces character tables in a context containing 100 cyclotomic coefficients.
    withAtLeastMaxRecDepth 4096 <| generateBasis s upper integral membership false
  else if membership.isSome then
    generateBasis s upper integral membership false
  else
    generateBasis s upper integral none false <|> generateBasis s upper integral none true

/-- A checked run can be shared by any number of basis and coefficient declarations. -/
register_label_attr cusp_basis_run

/-- Reuse a proof about the ordered selector without evaluating either search
program during construction of the basis or its Fourier lemmas. -/
register_label_attr cusp_basis_selection

private def useRun (run : Expr) : TacticM Bool := do
  let some (_, lhs, rhs) := (← inferType run).eq? | return false
  let_expr Search.basisWithExpansion _ _ _ last mode prefer := lhs | return false
  unless rhs.isAppOf ``Except.ok do return false
  unless ← isDefEq last (toExpr (some 99 : Option Nat)) do return false
  unless ← isDefEq mode (toExpr false) do return false
  unless ← isDefEq prefer (toExpr true) do return false
  let run ← Lean.Elab.Term.exprToSyntax run
  let tactic ← `(tactic| exact Search.basisWithCertifiedEntries $run
    (by first
      | assumption
      | obtain ⟨_, _, ht, _⟩ := Search.basis_ok_prefixes (Search.basisWithExpansion_basis $run)
        exact Search.isConrey_targetCharacter ht
      | obtain ⟨_, _, ht, _⟩ := Search.basis_ok_prefixes (Search.basisWithExpansion_basis $run)
        convert Search.isConrey_targetCharacter ht using 2 <;> exact Subsingleton.elim _ _)
    (by first | rfl | assumption | exact Eq.symm (by assumption)))
  tryTactic <| timeStage "search soundness and Fourier prefixes" <|
    Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| evalTactic tactic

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
  if N == 1 then return some 1
  let read (x : Expr) := do
    if x.isAppOf ``Search.targetCharacter then
      if let some label ← getNatValue? x.appArg! then return some label
    if let some label ← namedLabel? N x then return some label
    if ← isDefEq x principal then return some 1
    return none
  if let some label ← read χ then return some label
  for h in ← getLCtx do
    if h.type.isAppOf ``Search.CorrectSelection || h.type.isAppOf ``Search.IsConrey then
      let args := h.type.getAppArgs
      if ← withReducible (isDefEq χ args[3]!) then
        if let some a ← getNatValue? args[2]! then return some a
    let some (_, lhs, rhs) := h.type.eq? | continue
    if ← isDefEq χ lhs then
      if let some label ← read rhs then return some label
    if ← isDefEq χ rhs then
      if let some label ← read lhs then return some label
  return none

private def concreteWeight? (weight : Expr) : MetaM (Option Int) := do
  let weight ← instantiateMVars weight
  let reduced ← whnf weight
  (OptionT.mk (getIntValue? weight) <|> (do
    let_expr Int.ofNat n := reduced | failure
    return Int.ofNat (← OptionT.mk (getNatValue? n)))).run

/-- Recover the parameters by unification with the analytic character space.
This also accepts aliases for the submodule or its carrier. -/
private def spaceParameters (space : Expr) (label : Option Nat) :
    TacticM (Nat × Nat × Nat × Expr) := do
  let Nvar ← mkFreshExprMVar (mkConst ``Nat)
  let weight ← mkFreshExprMVar (mkConst ``Int)
  let character ← mkFreshExprMVar (← mkAppM ``DirichletCharacter #[mkConst ``Complex,Nvar])
  let submodule ← mkAppM ``cuspFormsWithCharacter #[weight,character]
  let carrier ← mkAppM ``Subtype #[← mkAppM ``SetLike.coe #[submodule]]
  unless ← isDefEq space carrier do
    throwError "cusp_basis: expected a character cusp space or a reducible alias, found {space}"
  let some N ← getNatValue? (← whnf (← instantiateMVars Nvar))
    | throwError "cusp_basis: expected a numeric level"
  let some k ← concreteWeight? weight
    | throwError "cusp_basis: expected a numeric weight, found {weight}"
  if k < 2 then throwError "cusp_basis: the product search requires weight at least two"
  let character ← instantiateMVars character
  let a ← match label with
    | some n => pure n
    | none => do
      let principal ← elabTerm (← `((1 : DirichletCharacter ℂ $(num N)))) none
      let some a ← inferLabel? N character principal
        | throwError "cusp_basis: specify (conrey := a) for this character"
      pure a
  return (N, k.toNat, a, character)

def requestForSpace (space : Expr) (d : Option Nat) (upper integral : Bool)
    (label : Option Nat := none) : TacticM SpaceRequest := do
  let (N, k, a, character) ← spaceParameters space label
  let χ ← Lean.Elab.Term.exprToSyntax character
  let last := if upper || integral then some 99 else none
  let result ← timeStage "Lean product search" (request N k a d upper integral false last)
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

/-- Turn the one requested label into the explicit character needed by the
dimension formula. This touches neither the primitive catalogue nor the selector. -/
private def targetForDimension (N a : ℕ) : TacticM Term := do
  if a == 1 then return ← `((1 : DirichletCharacter ℂ $(num N)))
  let .ok (_, c) := Search.lookupTarget N a
    | throwError "cusp_basis: invalid Conrey label {a} at level {N}"
  let xs := c.exponents.map num
  `(CharacterKernel.characterOfExponents (exponentTableHom $(num N) $(num c.order)
    [$xs,*] (by decide +kernel) (by decide +kernel)))

/-- The search stays unevaluated. The only numerical checks here are the dimension
formula for the requested index type and, for a named character, its Conrey label. -/
private def useSelection (space : Expr) (d : Nat) (label : Option Nat) : TacticM Bool := do
  let (N, k, a, character) ← spaceParameters space label
  if N == 1 then
    let actual := CharacterDimension.levelOneCuspDim k
    unless d == actual do
      throwError "cusp_basis: the goal has Fin {d}, but the dimension is {actual}"
  let χ ← Lean.Elab.Term.exprToSyntax character
  let dim ← `(by first
    | assumption
    | exact (finrank_character_level_one _ _ (by decide)).trans (by decide +kernel)
    | exact (CharacterDimension.finrank_eq_cuspDim (CharacterKernel.trivial _) _ (by decide)).trans
        (by decide +kernel)
    | exact (CharacterDimension.finrank_eq_cuspDim (CharacterKernel.ofExponents _) _ (by decide)).trans
        (by decide +kernel)
    | eisenstein_dimension)
  let construct (selection rank : Term) := do
    let tac ← `(tactic| exact Search.basisOfSelection (N := $(num N)) (k := $(num k))
      (a := $(num a)) (χ := $χ) (mode := false) (prefer := true) $selection $rank)
    tryTactic (Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| evalTactic tac)
  if 3 ≤ k then
    let identify ← `(by first
      | assumption
      | exact Search.isConrey_levelOne _
      | exact Search.isConrey_principal _
      | exact Search.isConrey_validTarget (by decide) (by decide) (by decide)
      | apply Search.isConrey_of_pairing <;> decide +kernel)
    let mut hχ := identify
    let mut rank := dim
    if character.isFVar || character.isAppOf ``Search.targetCharacter then
      let canonical ← targetForDimension N a
      hχ ← `(by first
        | exact $identify
        | have eq : $χ = $canonical := by first | assumption | exact Eq.symm (by assumption)
          rw [eq]
          exact $identify)
      rank ← `(by first
        | assumption
        | have eq : $χ = $canonical := Search.IsConrey.eq (a := $(num a)) $hχ $identify
          rw [eq]
          exact $dim)
    let selection ← `(Search.correctSelection (by decide) $hχ false true)
    if ← timeStage "search completeness and dimension" (construct selection rank) then return true
  let mut lemmas := #[]
  for h in ← getLCtx do
    if h.type.getForallBody.isAppOf ``Search.CorrectSelection then
      lemmas := lemmas.push h.toExpr
  for name in ← labelled `cusp_basis_selection do
    lemmas := lemmas.push (← mkConstWithFreshMVarLevels name)
  for h in lemmas do
    let (_, _, conclusion) ← forallMetaTelescope (← inferType h)
    unless conclusion.isAppOf ``Search.CorrectSelection do continue
    if let some level ← getNatValue? conclusion.getAppArgs[0]! then
      unless level == N do continue
    let rule ← Lean.Elab.Term.exprToSyntax h
    let selection ← `(by apply $rule <;> first | assumption | decide +kernel)
    if ← construct selection dim then return true
  if 3 ≤ k then
    throwError "cusp_basis: could not verify the dimension or Conrey label {a} at level {N}, weight {k}. Provide an IsConrey proof and the dimension for a symbolic character."
  return false

open scoped MatrixGroups in
elab_rules : tactic
  | `(tactic| cusp_basis $flags* $[(conrey := $label:num)]? $[(membership := $mem:tacticSeq)]?) =>
    withMainContext do
      let goal ← getMainTarget
      let some basis ← goalHead goal ``Module.Basis | throwUnsupportedSyntax
      let args := basis.getAppArgs
      let some fin ← goalHead args[0]! ``Fin | throwError "cusp_basis: expected a Fin index"
      if flags.isEmpty && mem.isNone && label.isNone then
        for h in ← getLCtx do
          if h.type.isAppOf ``Search.CorrectSelection then
            let selection ← Lean.Elab.Term.exprToSyntax h.toExpr
            let tac ← `(tactic| exact Search.basisOfSelection (mode := false) (prefer := true)
              $selection (by assumption))
            if ← tryTactic (Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| evalTactic tac) then
              return
          if h.type.isAppOf ``Search.IsConrey then
            let hχ ← Lean.Elab.Term.exprToSyntax h.toExpr
            let tac ← `(tactic| exact Search.basisOfSelection
              (Search.correctSelection (by first | assumption | omega) $hχ false true) (by assumption))
            if ← tryTactic (Lean.Elab.Term.withoutErrToSorry <| withoutRecover <| evalTactic tac) then
              return
          if ← useRun h.toExpr then return
        for name in ← labelled `cusp_basis_run do
          if ← useRun (← mkConstWithFreshMVarLevels name) then return
      let some d ← getNatValue? (← whnf fin.appArg!) | throwError "cusp_basis: expected a concrete dimension"
      let upper := flags.any (fun f ↦ f.raw[0].getAtomVal == "+upper_triangular")
      if d == 0 then
        let flag ← if upper then `(true) else `(false)
        if ← tryTactic (evalTactic (← `(tactic| exact flaggedEmptyCuspBasis $flag (basisOfFinrankZero (by first
            | assumption | eisenstein_dimension | (apply Nat.eq_zero_of_le_zero; $(← dimensionTac))))))) then return
      let integral := flags.any (fun f ↦ f.raw[0].getAtomVal ∈ ["+integral", "+integer"])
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
      if flags.isEmpty && mem.isNone then
        if ← useSelection args[2]! d (label.map (·.getNat)) then return
      let s ← requestForSpace args[2]! d upper integral (label.map (·.getNat))
      generate s upper integral mem

/-- Transport an on-demand basis along a supplied linear equivalence. -/
macro "cusp_basis" flags:cuspBasisFlag* " via " e:term : tactic =>
  `(tactic| exact Module.Basis.map (by cusp_basis $flags*) $e)

end WeightTwoCusps.Eisenstein.CuspBasis
