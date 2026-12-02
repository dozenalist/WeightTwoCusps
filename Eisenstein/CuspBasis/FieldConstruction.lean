module

public import Eisenstein.CuspBasis.PackedFieldProduct
public import Eisenstein.CuspBasis.SquareCertificate
public meta import Eisenstein.CuspBasis.CyclotomicTables
public meta import Eisenstein.CuspBasis.Producer
public meta import Eisenstein.CuspBasis.Reconstruction

/-! # Elaboration of constructive bases with nonreal character values -/

@[expose] public noncomputable section
open UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis

/-- Keep a checked prefix with its original product expression for the coefficient attribute. -/
def withVerifiedPrefix {p : ℕ} (f : ℍ → ℂ) (xs : List ℂ) (_ : first_coeffs p f = xs) := f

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
  dbg_trace "checking cyclotomic table: {rows.length} rows"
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
  dbg_trace "verified table"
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

private def factorTable (root : FieldRoot) (p : Nat) (f : FieldFactor) : TacticM RowTable := do
  let k := f.desc.weight
  let t := f.desc.dilation
  let α := f.α
  let β := f.β
  if α.data.level == 1 && β.data.level == 1 then
    let raw ← `(FourierTable.principal $(num root.order) $(num p) $(num k) $(num t)
      $(α.character) $(β.character) (by decide))
    return ← certify root raw f.form ((Eisenstein.Tactic.principalTable k t p).map fun x ↦ [x])
  let raw ← `(FourierTable.factor (m := $(num root.order)) $(α.model) $(β.model) $(num k) $(num t) $(α.character)
    $(β.character) $(α.values) $(β.values) (by decide) $(f.parityProof) $(num p))
  certify root raw f.form ((List.range p).map (factorPoly α.data β.data k t))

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
    (by rfl) (by rfl) (by decide) (by decide) (by rfl) $ok)
  certify root raw form rows

private def columns (r : Response) (root : FieldRoot) (p w : Nat)
    (getFactor : Factor → TacticM FieldFactor) (data : Array Product)
    (targetExps : Term) (square : Bool) : TacticM (Array FieldColumn) := do
  let table ← memo fun f ↦ do factorTable root p (← getFactor f)
  data.mapM fun col => do
    unless col.left.weight + col.right.weight == w do throwError "cusp_basis: incorrect column weight"
    let l ← getFactor col.left
    let h ← getFactor col.right
    let lt ← table col.left
    let rt ← table col.right
    let tab ← productTable root w p lt rt
    let raised (f : FieldFactor) := do
      let N := num r.level
      `(GP.CharacterExponents.mul
        (GP.CharacterExponents.changeLevel (M := $N) $(f.β.exponents) (by decide))
        (GP.CharacterExponents.changeLevel (M := $N) $(f.α.exponents) (by decide)))
    let le ← raised l
    let re ← raised h
    let hχ ← sealed (← `(GP.CharacterExponents.eq_of_values (($le).mul $re) $targetExps
      (by decide +kernel)))
    let member ← if square then
      `(disjointColumnMember (w := $(num w)) (t := $(num col.left.dilation)) (s := $(num col.right.dilation))
        (by decide) (by decide) (by decide) $(l.α.primitive) $(l.β.primitive)
        $(h.α.primitive) $(h.β.primitive) $(l.parityProof) $(h.parityProof)
        (by decide) (by decide) (factorProduct_values $hχ) (by decide +kernel))
    else
      `($hχ ▸ realizedProductColumn (w := $(num w)) (by decide) (by decide)
        $(l.realization) $(h.realization) 1 (Or.inl rfl))
    return ⟨tab,member⟩

private def combination (root : FieldRoot) (p : Nat) (cols : Array FieldColumn)
    (coords : Array (Nat × Scalar)) (square : Bool) : TacticM FieldColumn := do
  let mut tail ← `(([] : List (ℂ × (ℍ → ℂ))))
  let mut form ← `(productCombination $tail)
  let mut t : RowTable := ⟨List.replicate p [], ← `(FourierTable.empty $(num root.order) $(num p)), form⟩
  let mut member ← if square then `(memberNil _) else `(realizeNil)
  for (i,s) in coords.reverse do
    let some c := cols[i-1]? | throwError "cusp_basis: product index out of range"
    if i == 0 then throwError "cusp_basis: product indices start at one"
    let a := s.coeffs.toList
    let poly ← literal a
    let scale ← `(cyclotomicValue $(num root.order) $poly)
    tail ← `(($scale, $(c.table.form)) :: $tail)
    form ← `(productCombination $tail)
    let raw ← `(FourierTable.cons $poly $(c.table.term) $(t.term))
    t ← certify root raw form (List.zipWith (fun x y ↦ Poly.add (Poly.mul a x) y) c.table.rows t.rows)
    member ← if square then `(memberCons (s := $scale) $(c.membership) $member)
      else `(realizeCons (s := $scale) $(c.membership) $member)
  return ⟨t, member⟩

structure FieldVectors where
  root : FieldRoot
  forms : Array Term
  tables : Array Term
  members : Array Term

def fieldValue (m : Nat) (s : Scalar) : TacticM Term := do
  `(cyclotomicValue $(num m) $(← literal s.coeffs.toList))

def fieldVectors (r : Response) (useSquares : Bool) : TacticM FieldVectors := do
  let root ← FieldRoot.ofResponse r
  let getChar ← memo (characterInfo r)
  let getFactor ← memo (fieldFactor r getChar)
  let target ← getChar (r.level,r.conrey)
  let ws := 2 * r.weight
  let bound := characterSturmBound ws r.level + 1
  let squares := useSquares && !r.square_coordinates.isEmpty
  let p := max (if squares then bound else 0) (max r.count (1 + r.pivot_rows.foldl max 0))
  let cols ← columns r root p r.weight getFactor r.products target.exponents false
  let scols ← if squares then
      columns r root bound ws getFactor r.square_products
        (← `(($(target.exponents)).mul $(target.exponents))) true
    else pure #[]
  let mut forms := #[]
  let mut tables := #[]
  let mut members := #[]
  for h : j in [:r.coordinates.size] do
    let c ← combination root p cols r.coordinates[j] false
    unless c.table.rows.take r.count == r.prefixes[j]!.toList.map (·.coeffs.toList) do
      throwError "cusp_basis: the checked cyclotomic coefficients disagree with the PARI prefix"
    let xs ← `(($(← literal (c.table.rows.take r.count))).map (cyclotomicValue $(num r.field_order)))
    let pf ← sealed (← `(Eisenstein.Tactic.prefix_of_prefix (FourierTable.correct $(c.table.term))
      $(num r.count) (by decide)))
    forms := forms.push (← `(withVerifiedPrefix $(c.table.form) $xs $pf))
    tables := tables.push (← `(FourierTable.correct $(c.table.term)))
    if squares then
      let g ← combination root bound scols r.square_coordinates[j]! true
      let t ← `(FourierTable.take $(c.table.term) $(num bound) (by decide))
      let input := c.table.rows.take bound
      let sq ← certify root (← `(FourierTable.product $(num ws) $t $t))
        (← `(productColumn $(num ws) 1 $(c.table.form) $(c.table.form)))
        (FourierTable.convolution bound input input)
      unless sq.rows == g.table.rows do throwError "cusp_basis: incorrect square Sturm certificate"
      let χ := target.character
      members := members.push (← sealed (← `(memberOfSquare (χ := $χ) (k := $(num r.weight))
        (G := $(g.table.form)) (p := $(num bound)) $(c.membership) $(g.membership) (by decide +kernel)
        (by simpa only [productColumn_one] using
          (Eq.trans (FourierTable.correct $(sq.term)) (FourierTable.correct $(g.table.term)).symm)))))
  return ⟨root,forms,tables,members⟩

def fieldMatrix (d : Nat) (xs : Array (Array Scalar)) : TacticM Term := do
  let rs ← xs.mapM fun row ↦ do
    let entries ← row.mapM fun s ↦ literal s.coeffs.toList
    `(![$entries,*])
  `((![$rs,*] : Matrix (Fin $(num d)) (Fin $(num d)) Poly))

def fieldDual (r : Response) (root : FieldRoot) : TacticM Term := do
  sealed (← `(checkedDual $(root.relation) $(root.proof) $(← fieldMatrix r.dimension r.pivot_inverse)
    $(← fieldMatrix r.dimension r.pivot_coeffs) (by decide +kernel)))

end WeightTwoCusps.Eisenstein.CuspBasis
