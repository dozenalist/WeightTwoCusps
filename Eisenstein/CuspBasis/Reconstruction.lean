module

public import Dimension.Character.CharacterSturm
public import Dimension.Gamma_0.Index
public import Eisenstein.Tactic.PrefixCache
public meta import Eisenstein.CuspBasis.EvaluatePrefix
public meta import Eisenstein.CuspBasis.Simps
public import WeightTwoCusps.Basis.Basic
public import WeightTwoCusps.Tactic.EtaSimps
public meta import Mathlib.Tactic.FinCases
public meta import Mathlib.Tactic.NormNum
public meta import Mathlib.Tactic.Ring

/-! # Reconstructing a cusp form from its Sturm coefficients

The input list starts at the constant term and ends at the Sturm bound, inclusively.

1. Recover a certified prefix for each column of the supplied echelon basis, truncating a
   local or registered table if necessary.
2. Compute the coordinates by forward substitution at the increasing leading degrees.
   The forward substitution allows nonunit leading coefficients and gaps between pivots.
3. Verify the resulting linear combination at *every* supplied degree. Linearity carries
   this single finite calculation to the analytic cusp form. The character Sturm theorem
   proves uniqueness. Larger rational tables use a single kernel-checked list equality.
4. On a definition made this way, `@[cusp_form_simps]` registers the checked prefix as
   a simp lemma named `<definition>_first_coeffs` and in `eisenstein_cache`.

```lean
@[cusp_form_simps] def threeDelta : cuspFormsWithCharacter 12 (1 : DirichletCharacter ℂ 1) := by
  cusp_form_from_coeffs [0, 3] using deltaBasis
```
-/

@[expose] public noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped ModularForm

namespace WeightTwoCusps.Eisenstein

/-- The period-one character Sturm bound, expressed in computable arithmetic. -/
def characterSturmBound (k N : ℕ) : ℕ :=
  k * ⌊CongruenceIndex.psi N⌋₊ / 12

theorem characterSturmBound_eq (k N : ℕ) [NeZero N] :
    characterSturmBound k N = k * (Gamma0 N).index / 12 := by
  rw [characterSturmBound, ← CongruenceIndex.Gamma0_index', Nat.floor_natCast]

variable {N k n : ℕ} {χ : DirichletCharacter ℂ N}

/-- The period-one function associated with a column of a character basis. -/
abbrev basisColumn (b : Module.Basis (Fin n) ℂ (cuspFormsWithCharacter (k : ℤ) χ))
    (i : Fin n) : ℍ → ℂ := (b i).val

/-- A checked list of Sturm coefficients determines this explicit linear combination.
Use `cusp_form_from_coeffs xs using b` to infer the coordinates and check both conditions. -/
def cuspFormOfCoefficients [NeZero N]
    (b : Module.Basis (Fin n) ℂ (cuspFormsWithCharacter (k : ℤ) χ))
    (xs : List ℂ) (a : Fin n → ℂ)
    (_length : xs.length = characterSturmBound k N + 1)
    (_check : ∀ d : Fin xs.length,
      ∑ i, a i * (qExpansion 1 (basisColumn b i)).coeff d = xs[d.val]) :
    cuspFormsWithCharacter (k : ℤ) χ :=
  ∑ i, a i • b i

theorem cuspFormOfCoefficients_first_coeffs [NeZero N]
    (b : Module.Basis (Fin n) ℂ (cuspFormsWithCharacter (k : ℤ) χ))
    (xs : List ℂ) (a : Fin n → ℂ) (hl hc) :
    first_coeffs xs.length (cuspFormOfCoefficients b xs a hl hc).val = xs := by
  apply List.ext_getElem (first_coeffs_length ..)
  intro d hd hx
  rw [first_coeffs_getElem _ _ _ hd]
  let L := ((LinearMap.proj (0 : Fin 1)).comp (cuspFormCoefficients (k := (k : ℤ))
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) (fun _ ↦ d))).comp
    (cuspFormsWithCharacter (k : ℤ) χ).subtype
  change L (∑ i, a i • b i) = _
  simpa only [map_sum, map_smul, smul_eq_mul] using
    (show (∑ i, a i * L (b i)) = xs[d] from hc ⟨d, hx⟩)

/-- Check one finite coefficient table per basis element and do the remaining arithmetic
on its entries. Each table can be a truncation of a longer saved prefix. -/
theorem checkCoefficientsOfTables
    (b : Module.Basis (Fin n) ℂ (cuspFormsWithCharacter (k : ℤ) χ))
    (xs : List ℂ) (a : Fin n → ℂ) (table : Fin n → List ℂ)
    (rows : ∀ i, first_coeffs xs.length (basisColumn b i) = table i)
    (check : ∀ d : Fin xs.length, ∑ i, a i * ((table i)[d.val]?).getD 0 = xs[d.val]) :
    ∀ d : Fin xs.length, ∑ i, a i * (qExpansion 1 (basisColumn b i)).coeff d = xs[d.val] := by
  intro d
  simpa only [fun i ↦ qExpansion_coeff_eq_of_first_coeffs (rows i) d.val d.isLt] using check d

/-- Sum whole rational columns with one pass over each list. -/
def rationalColumnSum (m : ℕ) : {n : ℕ} → (Fin n → ℚ) → (Fin n → List ℚ) → List ℚ
  | 0, _, _ => List.replicate m 0
  | _ + 1, a, t => List.zipWith (fun x y ↦ a 0 * x + y) (t 0)
      (rationalColumnSum m (a ∘ Fin.succ) (t ∘ Fin.succ))

private theorem getElem_rationalColumnSum (m : ℕ) {n : ℕ} (a : Fin n → ℚ)
    (t : Fin n → List ℚ) (d : ℕ) (hd : d < (rationalColumnSum m a t).length) :
    (rationalColumnSum m a t)[d] = ∑ i, a i * ((t i)[d]?).getD 0 := by
  induction n with
  | zero => simp [rationalColumnSum]
  | succ n ih =>
    simp only [rationalColumnSum, List.length_zipWith, lt_min_iff] at hd
    simp only [rationalColumnSum, List.getElem_zipWith, Fin.sum_univ_succ,
      List.getElem?_eq_getElem hd.1, Option.getD_some, ih _ _ hd.2, Function.comp_apply]

/-- Transfer one checked equality of rational lists to all the complex coefficient rows.
The complex entries may be given in any notation for which their casts have been proved. -/
theorem checkRationalRows {xs : List ℂ} {a : Fin n → ℂ} {t : Fin n → List ℂ}
    (z : List ℚ) (w : Fin n → ℚ) (rows : Fin n → List ℚ)
    (hx : xs = z.map Rat.cast) (ha : ∀ i, a i = (w i : ℂ))
    (ht : ∀ i, t i = (rows i).map Rat.cast) (hc : rationalColumnSum z.length w rows = z) :
    ∀ d : Fin xs.length, ∑ i, a i * ((t i)[d.val]?).getD 0 = xs[d.val] := by
  subst xs
  intro d
  have hd : d.val < z.length := by simpa using d.isLt
  have hsum := getElem_rationalColumnSum z.length w rows d.val (by simpa [hc] using hd)
  simp only [hc] at hsum
  have hread (i : Fin n) : (((rows i).map (Rat.cast : ℚ → ℂ))[d.val]?).getD 0 =
      (((rows i)[d.val]?).getD 0 : ℚ) := by
    rw [List.getElem?_map]
    cases (rows i)[d.val]? <;> simp
  simpa only [ha, ht, hread, List.getElem_map, Rat.cast_sum, Rat.cast_mul] using
    congrArg (Rat.cast : ℚ → ℂ) hsum.symm

/-- Two cusp forms with identical coefficients through the character Sturm bound coincide. -/
theorem eq_of_characterSturmPrefix [NeZero N] (f g : cuspFormsWithCharacter (k : ℤ) χ)
    (h : first_coeffs (characterSturmBound k N + 1) f.val =
      first_coeffs (characterSturmBound k N + 1) g.val) : f = g := by
  apply cuspToModFormCharSpace_injective (k : ℤ) χ.toUnitHom
  apply sub_eq_zero.mp
  apply CharacterDimension.eq_zero_of_character_sturm (χ := χ)
  intro d hd
  have hlt : d < characterSturmBound k N + 1 := by rw [characterSturmBound_eq]; omega
  have he := congrArg (fun xs : List ℂ ↦ xs[d]?.getD 0) h
  have hf := qExpansion_coeff_eq_of_first_coeffs (rfl :
    first_coeffs (characterSturmBound k N + 1) f.val = _) d hlt
  have hg := qExpansion_coeff_eq_of_first_coeffs (rfl :
    first_coeffs (characterSturmBound k N + 1) g.val = _) d hlt
  have hcoe (u : cuspFormsWithCharacter (k : ℤ) χ) :
      ⇑(cuspToModFormCharSpace (k : ℤ) χ.toUnitHom u).val = ⇑u.val := by
    rw [coe_cuspToModFormCharSpace]
    rfl
  rw [← map_sub, hcoe]
  let L := ((LinearMap.proj (0 : Fin 1)).comp (cuspFormCoefficients (k := (k : ℤ))
    one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) (fun _ ↦ d))).comp
    (cuspFormsWithCharacter (k : ℤ) χ).subtype
  change L (f - g) = 0
  exact (map_sub L f g).trans (sub_eq_zero.mpr (hf.trans (he.trans hg.symm)))

end WeightTwoCusps.Eisenstein

end

public meta section

open Lean Meta Elab Tactic Qq Mathlib.Meta.NormNum
open WeightTwoCusps WeightTwoCusps.Eisenstein

namespace WeightTwoCusps.Eisenstein.Tactic

/-- Read up to `limit` entries of a concrete list, without evaluating its elements. -/
partial def readList (xs : Expr) (limit : Option Nat := none) :
    MetaM (Array Expr) := do
  let mut values := #[]
  let mut tail := xs
  while limit.all (values.size < ·) do
    checkSystem "cusp_form_from_coeffs"
    match_expr ← whnfD tail with
    | List.nil _ => break
    | List.cons _ x rest =>
      values := values.push x
      tail := rest
    | _ => throwError "expected a concrete coefficient list, got {xs}"
  return values

/-- Match both local prefix proofs and parameterized certificates from imported modules. -/
private def coveringTable? (p f : Expr) (count : Nat) : MetaM (Option (Array Expr × Expr)) := do
  let (args, _, type) ← forallMetaTelescope (← inferType p)
  let some (_, lhs, rhs) := type.eq? | return none
  let_expr first_coeffs m g := lhs | return none
  unless ← withReducible (isDefEq g f) do return none
  let some size ← getNatValue? (← whnfD m) | return none
  if size < count then return none
  let mut proof ← instantiateMVars (mkAppN p args)
  if proof.hasExprMVar then return none
  let mut values ← instantiateMVars rhs
  if let some literal ← CuspBasis.checkedSelectedWindow? values then
    proof ← mkEqTrans proof (← literal.getProof)
    values := literal.expr
  let some entries ← observing? (readList values count) | return none
  if entries.size != count then return none
  if size == count then return some (entries, proof)
  have c : Q(ℕ) := toExpr count
  have m : Q(ℕ) := m
  let h ← mkDecideProofQ q($c ≤ $m)
  return some (entries, ← mkAppM ``prefix_of_prefix #[proof, c, h])

private def complexLiteral (v : Rat) : MetaM Q(ℂ) := do
  let p : Q(ℂ) ← mkNumeral q(ℂ) v.num.natAbs
  let qv : Q(ℂ) ← if v.den == 1 then pure p else do
    let d : Q(ℂ) ← mkNumeral q(ℂ) v.den
    pure q($p / $d)
  return if v < 0 then q(-$qv) else qv

private def productTable (g h : Expr) (count : Nat) : MetaM (Array Expr × Expr) := do
  let prefixFn := mkApp (mkConst ``first_coeffs) (toExpr count)
  match_expr g with
  | CuspBasis.withVerifiedPrefix _ f _ pf =>
    if let some (entries, cert) ← coveringTable? pf f count then
      return (entries, ← mkEqTrans (← mkCongrArg prefixFn h) cert)
  | _ => pure ()
  let (values, model) ← rationalProductPrefix g count
  let entries ← values.mapM complexLiteral
  let some table ← checkRationalHint model (← mkListLit q(ℂ) entries) | failure
  return (entries.toArray, ← mkEqTrans (← mkCongrArg prefixFn h) (← table.getProof))

private def getTable (b : Expr) (index : Nat) (f : Expr) (count : Nat) :
    MetaM (Array Expr × Expr) := do
  for localDecl in ← getLCtx do
    unless localDecl.isImplementationDetail do
      if let some result ← coveringTable? localDecl.toExpr f count then return result
  for name in ← labelled `eisenstein_cache do
    if let some result ← coveringTable? (← mkConstWithFreshMVarLevels name) f count then
      return result
  -- A request past the stored precision can still use the product formula.
  if let some (g,h) ← productEntry? b index then
    if let some result ← observing? (productTable g h count) then return result
  let mut rules ← getSimpTheorems
  rules ← rules.addDeclToUnfold ``basisColumn
  let ctx ← Simp.mkContext {} (simpTheorems := #[rules])
    (congrTheorems := ← getSimpCongrTheorems)
  let (expanded, _) ← simp f ctx #[← Simp.getSimprocs]
  let eq ← expanded.getProof
  if let some result ← observing? (productTable expanded.expr eq count) then return result
  -- Some named basis lemmas expose a vector of functions at a numeral index.
  if let some body ← unfoldDefinition? expanded.expr (ignoreTransparency := true) then
    let (entry, _) ← simp body ctx #[← Simp.getSimprocs]
    let eq' ← mkEqTrans eq (← entry.getProof)
    if let some result ← observing? (productTable entry.expr eq' count) then return result
  throwError "cusp_form_from_coeffs needs a proved first_coeffs table of length {count} or \
    longer for {f}. Use @[cusp_basis_simps] on the basis or supply the prefix as a local theorem."

private def ratValue? (x : Q(ℂ)) : MetaM (Option Rat) := observing? do
  let ⟨r, _, _, _⟩ ← deriveRat x q(inferInstanceAs (DivisionRing ℂ))
  return r

private def normalizeCoordinate (e : Q(ℂ)) : MetaM Q(ℂ) := do
  let some v ← ratValue? e | return e
  complexLiteral v

/-- A symbolic pivot is usable once its vanishing or nonvanishing is established. -/
private def zeroAtPivot (x : Q(ℂ)) : MetaM Bool := do
  if let some v ← ratValue? x then return v == 0
  let ctx ← Simp.mkContext {} (simpTheorems := #[← getSimpTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp q($x = 0) ctx #[← Simp.getSimprocs]
  if r.expr.isConstOf ``True then return true
  if r.expr.isConstOf ``False then return false
  for decl in ← getLCtx do
    if ← withReducible (isDefEq decl.type q($x = 0)) then return true
    if ← withReducible (isDefEq decl.type q($x ≠ 0)) then return false
  throwError "cusp_form_from_coeffs cannot determine whether the pivot candidate {x} vanishes"

private def proveAtIndices (proofs : Array Expr) : TacticM Unit := do
  for p in proofs do
    let h ← Term.exprToSyntax p
    evalTactic (← `(tactic| refine Fin.cases $h ?_))
  evalTactic (← `(tactic| exact fun i ↦ i.elim0))

/-- Certify all rows in one kernel reduction over rational literals. The conversion proof
for a repeated complex scalar is shared by every occurrence, including zero entries. -/
private def proveRationalRows (inputs weights : Array Expr) (columns : Array (Array Expr)) :
    TacticM Bool := do
  let mut scalars : Std.HashMap Expr (Rat × Expr) := {}
  for entries in #[inputs, weights] ++ columns do
    for x in entries do
      unless scalars.contains x do
        let some v ← observing? (readRationalScalar x) | return false
        scalars := scalars.insert x v
  -- Check compatibility before adding a kernel declaration, so an erroneous list reports
  -- the first offending Fourier degree.
  for d in [:inputs.size] do
    let mut total : Rat := 0
    for i in [:weights.size] do
      let row := columns[i]!
      total := total + scalars[weights[i]!]!.1 * scalars[row[d]!]!.1
    unless total == scalars[inputs[d]!]!.1 do
      throwError "incompatible Sturm list at degree {d}: the reconstructed coefficient is {total}"
  let rat (x : Expr) := mkRawRatLit scalars[x]!.1
  let listProof (xs : Array Expr) : TacticM (Expr × Expr) := do
    let mut h ← mkEqRefl q(([] : List ℂ))
    let cons := mkApp (mkConst ``List.cons [.zero]) q(ℂ)
    for x in xs.reverse do
      h ← mkCongr (← mkCongrArg cons scalars[x]!.2) h
    return (← mkListLit q(ℚ) (xs.map rat).toList, h)
  let (z, hx) ← listProof inputs
  let rows ← columns.mapM listProof
  let w := PiFin.mkLiteralQ (α := q(ℚ)) (n := weights.size) fun i ↦ rat weights[i.val]!
  let t := PiFin.mkLiteralQ (α := q(List ℚ)) (n := rows.size) fun i ↦ rows[i.val]!.1
  let sum ← mkAppM ``rationalColumnSum #[toExpr inputs.size, w, t]
  let name ← withOptions (Lean.Elab.async.set · false) <|
    mkAuxLemma [] (← mkEq sum z) (← mkEqRefl z)
  let z ← Term.exprToSyntax z
  let w ← Term.exprToSyntax w
  let t ← Term.exprToSyntax t
  let hx ← Term.exprToSyntax hx
  let hc ← Term.exprToSyntax (mkConst name)
  evalTactic (← `(tactic| refine checkRationalRows $z $w $t $hx ?_ ?_ $hc))
  proveAtIndices (weights.map fun x ↦ scalars[x]!.2)
  proveAtIndices (rows.map Prod.snd)
  return true

/-- Read the certified columns once and perform forward substitution. A final independent
table identity checks the proposed coordinates at all degrees. -/
elab "cusp_form_from_coeffs " xs:term " using " b:term : tactic => withMainContext do
  let xsE ← Term.elabTermEnsuringType xs q(List ℂ)
  let inputs ← readList xsE
  let basis ← instantiateMVars (← Term.elabTerm b none)
  let basisType ← whnfR (← inferType basis)
  unless basisType.isAppOf ``Module.Basis do throwErrorAt b "expected a Module.Basis"
  let idx := basisType.getAppArgs[0]!
  let_expr Fin dim := idx | throwErrorAt b "expected a Fin-indexed basis"
  let some n ← getNatValue? (← whnfD dim) | throwErrorAt b "expected a concrete basis dimension"
  let mut residual := inputs
  let mut weights := #[]
  let mut columns := #[]
  let mut rowProofs := #[]
  let mut nextDegree := 0
  for j in List.finRange n do
    let index := toExpr j
    let f ← mkAppM ``basisColumn #[basis, index]
    let (row, cert) ← getTable basis j.val f inputs.size
    columns := columns.push row
    rowProofs := rowProofs.push cert
    let mut pivot := 0
    while h : pivot < row.size do
      unless ← zeroAtPivot row[pivot] do break
      pivot := pivot + 1
    unless nextDegree ≤ pivot && pivot < row.size do
      throwErrorAt b "basis column {j} has no increasing leading degree in the Sturm prefix"
    nextDegree := pivot + 1
    have r : Q(ℂ) := residual[pivot]!
    have lead : Q(ℂ) := row[pivot]!
    let w ← normalizeCoordinate q($r / $lead)
    weights := weights.push w
    for d in [nextDegree:inputs.size] do
      have x : Q(ℂ) := residual[d]!
      have y : Q(ℂ) := row[d]!
      unless (← ratValue? y) == some 0 do
        residual := residual.set! d (← normalizeCoordinate q($x - $w * $y))
  let w ← Term.exprToSyntax (PiFin.mkLiteralQ (α := q(ℂ)) (n := n) (fun i ↦ weights[i.val]!))
  let tables ← columns.mapM fun row ↦ mkListLit q(ℂ) row.toList
  let rows ← Term.exprToSyntax (PiFin.mkLiteralQ (α := q(List ℂ)) (n := n)
    (fun i ↦ tables[i.val]!))
  let m ← Term.exprToSyntax (toExpr inputs.size)
  evalTactic (← `(tactic| refine cuspFormOfCoefficients $b $xs $w
    (by change $m = _; decide +kernel) ?_))
  evalTactic (← `(tactic| apply checkCoefficientsOfTables _ _ _ $rows))
  proveAtIndices rowProofs
  -- For a few entries, direct simplification avoids constructing the rational cast witnesses.
  if inputs.size * n ≥ 16 then
    if ← proveRationalRows inputs weights columns then return
  evalTactic (← `(tactic| intro d; fin_cases d <;>
    norm_num [Fin.sum_univ_succ, Fin.val_succ, Complex.I_mul_I] <;>
    first | (ring_nf <;> simp [Complex.I_sq] <;> done)
          | (field_simp <;> ring <;> done)))

private partial def reconstructionArgs (e : Expr) : MetaM (Array Expr) := do
  checkSystem "cusp_form_simps"
  let e := e.headBeta.consumeMData
  if e.isAppOf ``cuspFormOfCoefficients then return e.getAppArgs
  if let .letE _ _ value body _ := e then return ← reconstructionArgs (body.instantiate1 value)
  let some body ← unfoldDefinition? e (ignoreTransparency := true)
    | throwError "cusp_form_simps expects a definition made with cuspFormOfCoefficients"
  reconstructionArgs body

syntax (name := cusp_form_simps) "cusp_form_simps" : attr

initialize cuspFormSimpsAttribute : ParametricAttribute (Array Name) ←
  registerParametricAttribute {
    name := `cusp_form_simps
    descr := "Generate and cache the certified Sturm prefix of a reconstructed form"
    applicationTime := .afterCompilation
    getParam := fun src ref => MetaM.run' do
      let info ← withoutExporting <| getConstInfo src
      forallTelescope info.type fun params _ => do
        let levels := info.levelParams.map Level.param
        let f := mkAppN (mkConst src levels) params
        let args ← reconstructionArgs f
        let proof := mkAppN (mkConst ``cuspFormOfCoefficients_first_coeffs) args
        let some (_, lhs, rhs) := (← inferType proof).eq? | unreachable!
        let_expr first_coeffs count _ := lhs | unreachable!
        let fn ← mkAppM ``DFunLike.coe #[← mkAppM ``Subtype.val #[f]]
        let count := match ← observing? (readList rhs) with
          | some entries => toExpr entries.size
          | none => count
        let type ← mkForallFVars params (← mkEq (← mkAppM ``first_coeffs #[count, fn]) rhs)
        let name := src.appendAfter "_first_coeffs"
        checkNotAlreadyDeclared name
        addDecl (.thmDecl {
          name, levelParams := info.levelParams, type
          value := ← mkLambdaFVars params proof })
        addDeclarationRangesFromSyntax name (← getRef) ref
        addSimpTheorem simpExtension name true false .global 1000
        let cache ← ofExcept <| getAttributeImpl (← getEnv) `eisenstein_cache
        cache.add name ref .global
        return #[name] }

initialize Mathlib.Tactic.registerGeneratingAttr `cusp_form_simps fun src ref kind => do
  cuspFormSimpsAttribute.attr.add src ref kind
  return (cuspFormSimpsAttribute.getParam? (← getEnv) src).get!

end WeightTwoCusps.Eisenstein.Tactic
