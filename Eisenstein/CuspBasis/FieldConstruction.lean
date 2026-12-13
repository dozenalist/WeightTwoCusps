module

public import Eisenstein.CuspBasis.PackedFieldProduct
public import Eisenstein.CuspBasis.Simps
public import Eisenstein.CuspBasis.SquareCertificate
public import Eisenstein.CuspBasis.DifferenceTable
public meta import Eisenstein.CuspBasis.DifferenceTable
public meta import Eisenstein.CuspBasis.Search
import Mathlib.NumberTheory.PrimesCongruentOne
public meta import Eisenstein.CuspBasis.CyclotomicTables
public meta import Eisenstein.CuspBasis.HexInverse
public meta import Eisenstein.CuspBasis.Producer
public meta import Eisenstein.CuspBasis.Reconstruction

/-! # Elaboration of constructive bases with nonreal character values -/

@[expose] public noncomputable section
open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Transport the nebentypus while keeping the product expression fixed. -/
def realizeAtCharacter {N : ℕ} [NeZero N] {w : ℤ} {χ ψ : DirichletCharacter ℂ N}
    {F : ℍ → ℂ} (h : χ = ψ) (a : CharacterRealization w χ F) : CharacterRealization w ψ F :=
  h ▸ a

/-- Keep the coefficients already checked for the split Hecke witnesses at
the front of a longer symbolic window. Queries there need no new convolutions. -/
def FourierTable.extend {m s p : ℕ} [NeZero m] {f : ℍ → ℂ}
    (a : FourierTable m s f) (b : FourierTable m p f) (h : s ≤ p) : FourierTable m p f where
  rows := a.rows ++ b.rows.drop s
  analytic := b.analytic
  correct := by
    rw [List.map_append, List.map_drop, ← a.correct, ← b.correct]
    rw [Eisenstein.Tactic.prefix_of_prefix (rfl : first_coeffs p f = _) s h]
    exact (List.take_append_drop ..).symm

@[cusp_basis_prefix] theorem verifiedPrefix {p : ℕ} (f : ℍ → ℂ) (xs : List ℂ) (h : first_coeffs p f = xs) :
    first_coeffs p (withVerifiedPrefix f xs h) = xs := h

end WeightTwoCusps.Eisenstein.CuspBasis
end

public meta section
open Lean Elab Tactic Meta UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

abbrev Term := TSyntax `term
def num (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
def intLit (i : Int) : TacticM Term := do
  let a := num i.natAbs
  if i < 0 then `((-$a)) else pure a

def charTerm (r : Response) (c : Label) : TacticM Term := do
  let N := num c.1
  if c.2 == 1 then return ← `((1 : DirichletCharacter ℂ $N))
  let some table := r.characters.find? (fun x ↦ (x.level,x.conrey) == c)
    | throwError "cusp_basis: missing character data for {c}"
  unless table.exponents.size == c.1 && table.order > 0 do throwError "cusp_basis: invalid character table"
  let xs := table.exponents.map (num ·.toNat)
  `(CharacterKernel.characterOfExponents (exponentTableHom $N $(num table.order)
      [$xs,*] (by decide +kernel) (by decide +kernel)))

private def literal {α : Type} [ToExpr α] (a : α) : TacticM Term :=
  Lean.Elab.Term.exprToSyntax (toExpr a)

private def elaborated (stx : Term) : TacticM Expr := do
  instantiateMVars (← elabTerm stx none)

/-- Share a closed proof after the kernel has checked it. -/
private def checkedLemma (pf : Expr) (type : Expr) : TacticM Expr :=
  withOptions (Lean.Elab.async.set · false) do
    return mkConst (← mkAuxLemma [] type pf)

private def sealed (stx : Term) : TacticM Term := do
  let e ← elaborated stx
  Lean.Elab.Term.exprToSyntax (← checkedLemma e (← inferType e))

structure FieldRoot where
  order : Nat
  lower : Poly
  relation : Term
  proof : Term

def FieldRoot.ofResponse (r : Response) : TacticM FieldRoot := do
  let a ← literal r.root_lower.toList
  let h ← sealed (← `(checkedRoot (m := $(num r.field_order)) $a $(← literal r.root_num.toList)
    $(← literal r.root_den.toList) (by decide +kernel) (by decide +kernel)))
  let lower := r.root_lower.toList.map (fun z ↦ (z : Rat))
  return ⟨r.field_order, lower, ← literal lower, h⟩

private structure CharacterInfo where
  character : Term
  data : CharData
  model : Term
  values : Term
  exponents : Term
  sign : Term
  primitive : Term

private def characterInfo (r : Response) (c : Label) : TacticM CharacterInfo := do
  let m := num r.field_order
  let N := num c.1
  let χ ← Lean.Elab.Term.exprToSyntax (← elaborated (← charTerm r c))
  let some info := r.characters.find? (fun t ↦ (t.level,t.conrey) == c)
    | throwError "cusp_basis: missing character {c}"
  let data : CharData := if c.2 == 1 then ⟨c.1,0,[]⟩
    else ⟨c.1,r.field_order / info.order,info.exponents.toList.map Int.toNat⟩
  let model ← `((⟨$N, $(num data.stride), $(← literal data.exps)⟩ : CharData))
  if c.2 == 1 then
    return ⟨χ, data, model, ← `(fun n ↦ charPoly_principal $m $N n),
      ← `((GP.CharacterExponents.principal : GP.CharacterExponents $m $χ)),
      ← `(MulChar.one_apply (R' := ℂ) (isUnit_one.neg : IsUnit (-1 : ZMod $N))),
      ← `(DirichletCharacter.isPrimitive_one_level_one)⟩
  let e ← elaborated χ
  let hom := e.appArg!
  let args := hom.getAppArgs
  let syntaxOf := Lean.Elab.Term.exprToSyntax
  let values ← `(charPoly_table (r := $(num info.order)) (m := $m) $(num data.stride)
    (by decide) $(← syntaxOf args[args.size-3]!) $(← syntaxOf args[args.size-2]!) $(← syntaxOf args.back!))
  let E ← syntaxOf hom
  let exps ← `((GP.CharacterExponents.catalogue $E (by decide) : GP.CharacterExponents $m $χ))
  let sign ← if info.exponents.back! == 0 then
      `(character_neg_one_even (CharacterKernel.ofExponents $E) (by decide +kernel))
    else `(character_neg_one_odd (CharacterKernel.ofExponents $E) (by decide +kernel))
  return ⟨χ, data, model, values, exps, ← sealed sign,
    ← sealed (← `(primitive_of_kernel (CharacterKernel.ofExponents $E) (by decide +kernel)))⟩

private structure RowTable where
  rows : List Poly
  term : Term
  form : Term

/-- Normalize once per distinct factor or column. Later convolutions use numeral
rows and the sealed equality, so they do not unfold earlier Fourier calculations. -/
private def certify (root : FieldRoot) (raw form : Term) (rows : List Poly) : TacticM RowTable := do
  let values := rows.map fun x ↦ Poly.trim (Poly.reduce root.lower x)
  let t ← elaborated (← `(FourierTable.normalize $(root.relation) $(root.proof) $raw))
  let lit := toExpr values
  let model ← mkAppM ``FourierTable.rows #[t]
  let same ← checkedLemma (← mkEqRefl lit) (← mkEq model lit)
  let known ← mkAppM ``FourierTable.replaceRows #[t, lit, same]
  let proof ← mkAppM ``FourierTable.correct #[known]
  let (_, lhs, rhs) := (← inferType proof).eq?.get!
  let h ← checkedLemma proof (← mkEq lhs (mkApp rhs.appFn! lit))
  let analytic ← mkAppM ``FourierTable.analytic #[t]
  let ha ← checkedLemma analytic (← inferType analytic)
  let tab ← mkAppM ``FourierTable.mk #[lit,ha,h]
  return ⟨values, ← Lean.Elab.Term.exprToSyntax tab, form⟩

private structure FieldFactor where
  desc : Factor
  α : CharacterInfo
  β : CharacterInfo
  parityProof : Term
  form : Term
  realization : Term

private def fieldFactor (r : Response) (getChar : Label → TacticM CharacterInfo) (f : Factor) :
    TacticM FieldFactor := do
  let α ← getChar f.alpha
  let β ← getChar f.beta
  let k := num f.weight
  let t := num f.dilation
  let hp ← sealed (← `((by simp only [$(β.sign):term, $(α.sign):term] <;> norm_num :
    $(β.character) (-1) * $(α.character) (-1) = (-1 : ℂ)^($k : ℕ))))
  let form ← `(productFactor $k $(α.character) $(β.character) $t)
  let realizer ← `(productFactorRealization (N := $(num r.level)) $(β.character) $(α.character)
    $k $t (by decide) $hp $(β.primitive) $(α.primitive))
  return ⟨f,α,β,hp,form,realizer⟩

private def factorWindow (root : FieldRoot) (p : Nat) (f : FieldFactor) : TacticM Term := do
  let k := f.desc.weight
  let t := f.desc.dilation
  let α := f.α
  let β := f.β
  if α.data.level == 1 && β.data.level == 1 then
    return ← `(FourierTable.principal $(num root.order) $(num p) $(num k) $(num t)
      $(α.character) $(β.character) (by decide))
  `(FourierTable.factor (m := $(num root.order)) $(α.model) $(β.model) $(num k) $(num t) $(α.character)
    $(β.character) $(α.values) $(β.values) (by decide) $(f.parityProof) $(num p))

private def factorTable (root : FieldRoot) (p : Nat) (f : FieldFactor) : TacticM RowTable := do
  let k := f.desc.weight
  let t := f.desc.dilation
  let rows := if f.α.data.level == 1 && f.β.data.level == 1 then
      (Eisenstein.Tactic.principalTable k t p).map fun x ↦ [x]
    else (List.range p).map (factorPoly f.α.data f.β.data k t)
  certify root (← factorWindow root p f) f.form rows

private def memo {α β : Type} [BEq α] (build : α → TacticM β) : TacticM (α → TacticM β) := do
  let cache ← IO.mkRef (#[] : Array (α × β))
  return fun x => do
    if let some (_,v) := (← cache.get).find? (·.1 == x) then return v
    let v ← build x
    cache.modify (·.push (x,v))
    return v

private structure FieldColumn where
  table : RowTable
  membership : Term

private def overDenominator (d : Nat) (xs : List Poly) : Grid :=
  xs.map fun row ↦ row.map fun x ↦ x.num * (d / x.den : Nat)

private def productTable (root : FieldRoot) (w p : Nat) (a b : RowTable) : TacticM RowTable := do
  let form ← `(productColumn $(num w) 1 $(a.form) $(b.form))
  let rows := FourierTable.convolution p a.rows b.rows
  let denominator (xs : List Poly) := xs.foldl (fun d row ↦ row.foldl (fun k x ↦ k.lcm x.den) d) 1
  let da := denominator a.rows
  let db := denominator b.rows
  let xs ← literal (overDenominator da a.rows)
  let ys ← literal (overDenominator db b.rows)
  let zs ← literal (overDenominator (da*db) rows)
  let ok ← sealed (← `((by decide +kernel : Grid.check $(num p) $xs $ys $zs = true)))
  let raw ← `(Grid.product $(num w) $(a.term) $(b.term) $(num da) $(num db) $xs $ys $zs
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by rfl) $ok)
  certify root raw form rows

private def columns (r : Response) (root : FieldRoot) (p : Nat)
    (getFactor : Factor → TacticM FieldFactor) (targetExps : Term) : TacticM (Array FieldColumn) := do
  let table ← memo fun f ↦ do factorTable root p (← getFactor f)
  let w := r.weight
  r.products.mapM fun col => do
    unless col.left.weight + col.right.weight == w do throwError "cusp_basis: incorrect column weight"
    let l ← getFactor col.left
    let lt ← table col.left
    let raised (f : FieldFactor) := do
      let N := num r.level
      `(GP.CharacterExponents.mul
        (GP.CharacterExponents.changeLevel (M := $N) $(f.β.exponents) (by decide))
        (GP.CharacterExponents.changeLevel (M := $N) $(f.α.exponents) (by decide)))
    let le ← raised l
    if col.right == Factor.unit then
      let hχ ← sealed (← `(GP.CharacterExponents.eq_of_values $le $targetExps (by decide +kernel)))
      return ⟨lt, ← `(realizeAtCharacter $hχ $(l.realization))⟩
    let h ← getFactor col.right
    let rt ← table col.right
    let tab ← productTable root w p lt rt
    let re ← raised h
    let hχ ← sealed (← `(GP.CharacterExponents.eq_of_values (($le).mul $re) $targetExps
      (by decide +kernel)))
    let member ← Lean.Elab.Term.exprToSyntax (← elaborated (← `(realizeAtCharacter $hχ
      (realizedProductColumn (w := $(num w)) (by decide) (by decide)
        $(l.realization) $(h.realization) 1 (Or.inl rfl)))))
    return ⟨tab,member⟩

private def combination (root : FieldRoot) (p : Nat) (cols : Array FieldColumn)
    (coords : Array (Nat × Scalar)) (cuspidal : Bool) : TacticM FieldColumn := do
  let mut tail ← `(([] : List (ℂ × (ℍ → ℂ))))
  let mut form ← `(productCombination $tail)
  let mut t : RowTable := ⟨List.replicate p [], ← `(FourierTable.empty $(num root.order) $(num p)), form⟩
  let mut member ← if cuspidal then `(memberNil _) else `(realizeNil)
  for (i,s) in coords.reverse do
    let some c := cols[i-1]? | throwError "cusp_basis: product index out of range"
    if i == 0 then throwError "cusp_basis: product indices start at one"
    let a := s.coeffs.toList
    let poly ← literal a
    let scale ← `(cyclotomicValue $(num root.order) $poly)
    member ← if cuspidal then `(memberCons (s := $scale) (F := $(c.table.form)) (ts := $tail)
        $(c.membership) $member)
      else `(realizeCons (s := $scale) (F := $(c.table.form)) (ts := $tail) $(c.membership) $member)
    tail ← `(($scale, $(c.table.form)) :: $tail)
    form ← `(productCombination $tail)
    let raw ← `(FourierTable.cons $poly $(c.table.term) $(t.term))
    t ← certify root raw form (List.zipWith (fun x y ↦ Poly.add (Poly.mul a x) y) c.table.rows t.rows)
  return ⟨t, member⟩

structure FieldVectors where
  root : FieldRoot
  forms : Array Term
  prefixes : Array Term
  tables : Array Term
  members : Array Term

/-- At a split prime every Hecke difference is cuspidal. Solve for the requested
vectors in those differences and certify each equality only through Sturm. -/
private def differenceColumns (r : Response) (root : FieldRoot) (prime : Nat)
    (cols : Array FieldColumn) : TacticM (Array FieldColumn × Search.Echelon) := do
  let mut diffs := #[]
  for c in cols do
    let a ← Lean.Elab.Term.exprToSyntax (← elaborated c.membership)
    let g ← `(differenceForm (p := $(num prime)) (by decide) (by decide +kernel)
      (by decide +kernel) $a)
    let form ← `((($g).val : UpperHalfPlane → ℂ))
    let raw ← `(differenceTable (p := $(num prime)) (by decide) (by decide +kernel)
      (by decide +kernel) $a $(c.table.term) $(num r.sturm_bound) (by decide))
    let xs := (List.range (r.sturm_bound + 1)).map (differenceCoeff r.weight prime c.table.rows)
    let tab ← certify root raw form xs
    diffs := diffs.push (⟨tab, ← `(⟨$g, rfl⟩)⟩ : FieldColumn)
  let rows ← ofExcept <| Search.coordinateRows (.ofOrder root.order) (r.sturm_bound + 1)
    (diffs.map fun c ↦ c.table.rows.toArray)
  return (diffs, rows)

def fieldValue (m : Nat) (s : Scalar) : TacticM Term := do
  `(cyclotomicValue $(num m) $(← literal s.coeffs.toList))

/-- Give the coefficient attribute a proved symbolic window. Constructing this
term does not multiply the two series through degree 99. -/
private def symbolicWindow (r : Response) (root : FieldRoot) (getFactor : Factor → TacticM FieldFactor)
    (p : Nat) : TacticM (Array (Nat × Scalar) → TacticM Term) := do
  let factor ← memo fun f => do factorWindow root p (← getFactor f)
  let columns ← r.products.mapM fun col => do
    let l ← factor col.left
    if col.right == Factor.unit then return l
    `(FourierTable.product $(num r.weight) $l $(← factor col.right))
  return fun coords => do
    let mut t ← `(FourierTable.empty $(num root.order) $(num p))
    for (i,s) in coords.reverse do
      let some c := columns[i-1]? | throwError "cusp_basis: invalid coordinate"
      t ← `(FourierTable.cons $(← literal s.coeffs.toList) $c $t)
    `(FourierTable.normalize $(root.relation) $(root.proof) $t)

def fieldVectors (r : Response) (proveMembership : Bool) (deferWindow := false) : TacticM FieldVectors := do
  let root ← FieldRoot.ofResponse r
  let getChar ← memo (characterInfo r)
  let getFactor ← memo (fieldFactor r getChar)
  let target ← getChar (r.level,r.conrey)
  let bound := r.sturm_bound + 1
  if hn : r.level = 0 then throwError "cusp_basis: level must be positive" else
  let prime := Nat.find (Nat.exists_prime_gt_modEq_one r.level hn)
  let p := max (if proveMembership then prime * r.sturm_bound + 1 else 0)
    (max (if deferWindow then 0 else r.count) (1 + r.pivot_rows.foldl max 0))
  let cols ← columns r root p getFactor target.exponents
  let differences ← if proveMembership then some <$> differenceColumns r root prime cols else pure none
  let window ← if deferWindow then some <$> symbolicWindow r root getFactor 100 else pure none
  let mut forms := #[]
  let mut prefixes := #[]
  let mut tables := #[]
  let mut members := #[]
  for h : j in [:r.coordinates.size] do
    let c ← combination root p cols r.coordinates[j] false
    let count := min r.count p
    unless c.table.rows.take count == (r.prefixes[j]!.toList.take count).map (·.coeffs.toList) do
      throwError "cusp_basis: the checked cyclotomic coefficients disagree with the search prefix"
    let (xs,pf) ← if let some make := window then do
        let t ← if p < 100 then
            elaborated (← `(FourierTable.extend $(c.table.term) $(← make r.coordinates[j]) (by decide)))
          else elaborated (← `(FourierTable.take $(c.table.term) 100 (by decide)))
        let pf ← mkAppM ``FourierTable.correct #[t]
        let rows ← mkAppM ``FourierTable.rows #[t]
        let rhs ← mkAppM ``productWindow #[toExpr r.level, toExpr r.weight, toExpr r.conrey,
          toExpr j, toExpr r.field_order, rows]
        pure (← Lean.Elab.Term.exprToSyntax rhs, ← Lean.Elab.Term.exprToSyntax pf)
      else do
        let xs ← `(($(← literal (c.table.rows.take r.count))).map (cyclotomicValue $(num r.field_order)))
        let pf ← sealed (← `(Eisenstein.Tactic.prefix_of_prefix (FourierTable.correct $(c.table.term))
          $(num r.count) (by decide)))
        pure (xs,pf)
    forms := forms.push (← `(withVerifiedPrefix $(c.table.form) $xs $pf))
    prefixes := prefixes.push xs
    tables := tables.push (← `(FourierTable.correct $(c.table.term)))
    if let some (diffs, rows) := differences then
      let some solution := Search.solveColumn (.ofOrder root.order) rows diffs.size
          (c.table.rows.take bound).toArray
        | throwError "cusp_basis: could not express the vector in the split Hecke differences"
      let coords := (Search.sparseCoordinates diffs.size solution).map fun (i, v) ↦
        (i, Scalar.mk v.toArray)
      let g ← combination root bound diffs coords true
      unless c.table.rows.take bound == g.table.rows do
        throwError "cusp_basis: the split Hecke differences disagree at a Sturm coefficient"
      let w := num r.weight
      let χ := target.character
      let F := c.table.form
      let G := g.table.form
      let modular ← Lean.Elab.Term.exprToSyntax (← elaborated (← `(($(c.membership) :
        CharacterRealization $w $χ $F))))
      let cuspidal ← sealed (← `(($(g.membership) :
        ∃ f : cuspFormsWithCharacter $w $χ, (f.val : UpperHalfPlane → ℂ) = $G)))
      let t ← `(FourierTable.take $(c.table.term) $(num bound) (by decide))
      let eq ← sealed (← `(((FourierTable.correct $t).trans (FourierTable.correct $(g.table.term)).symm :
        first_coeffs $(num bound) $F = first_coeffs $(num bound) $G)))
      members := members.push (← sealed (← `(memberOfCuspPrefix (k := $w) (χ := $χ) (F := $F)
        (G := $G) (count := $(num bound)) $modular $cuspidal (by decide +kernel) $eq)))
  return ⟨root, forms, prefixes, tables, members⟩

def fieldMatrix (d : Nat) (xs : Array (Array Scalar)) : TacticM Term := do
  let rs ← xs.mapM fun row ↦ do
    let entries ← row.mapM fun s ↦ literal s.coeffs.toList
    `(![$entries,*])
  `((![$rs,*] : Matrix (Fin $(num d)) (Fin $(num d)) Poly))

def fieldDual (r : Response) (root : FieldRoot) : TacticM Term := do
  sealed (← `(checkedDual $(root.relation) $(root.proof) $(← fieldMatrix r.dimension r.pivot_inverse)
    $(← fieldMatrix r.dimension r.pivot_coeffs) (by decide +kernel)))

/-- Generate the dual in Lean and check it against the original minor at the
specified root. Only the checked complex identity enters the basis proof. -/
def hexMinorCertificate (r : Response) (root : Option FieldRoot) : TacticM (Term × Term × Term) := do
  let (m, lower, relation, proof) ← match root with
    | some f => pure (r.field_order, f.lower, f.relation, f.proof)
    | none => pure (1, [1], ← `(([1] : Poly)), ← `(rationalRoot))
  let entries := r.pivot_coeffs.map (·.map (fun s => s.coeffs.toList))
  let some inverse := hexMinorInverse? lower entries
    | throwError "cusp_basis: Hex could not invert the Fourier minor"
  let dual ← fieldMatrix r.dimension (inverse.map (·.map (fun p => Scalar.mk p.toArray)))
  let minor ← fieldMatrix r.dimension r.pivot_coeffs
  let identity ← sealed (← `(checkedDual $relation $proof $dual $minor (by decide +kernel)))
  let evaluate (matrix : Term) := `((fun i j ↦ cyclotomicValue $(num m) ($matrix i j) :
    Matrix (Fin $(num r.dimension)) (Fin $(num r.dimension)) ℂ))
  return (← evaluate dual, ← evaluate minor, identity)

end WeightTwoCusps.Eisenstein.CuspBasis
