module

public import Eisenstein.CuspBasis.Search.Selected
import Eisenstein.CuspBasis.Search.ExhaustiveComplete
import Eisenstein.CuspBasis.Search.CyclotomicInverseComplete
import Eisenstein.CuspBasis.Search.ReferenceWindow
import all Eisenstein.CuspBasis.Search.MatrixComplete
import all Eisenstein.CuspBasis.Search.InsertionComplete
import all Eisenstein.CuspBasis.Search.EchelonSpan
import all Eisenstein.CuspBasis.Search.PivotRank
import all Eisenstein.CuspBasis.Search.ReducedColumns
import all Eisenstein.CuspBasis.Search.Certificate
import all Eisenstein.CuspBasis.Search.LinearAlgebra
import all Eisenstein.CuspBasis.Search.Soundness
import all Eisenstein.CuspBasis.Search.TargetLoop
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Fourier
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Composite

/-!
# The first Fourier coefficient of the selected cusp basis

In a nonzero character space the first pivot must be one. Otherwise every
cusp form would have zero first coefficient, contradicting the first
coefficient formula for a Hecke translate of a nonzero echelon row.
-/

noncomputable section

open Module Submodule UpperHalfPlane CongruenceSubgroup HeckeRing.GL2
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {m h : ℕ} [NeZero m]

private theorem ordered_insert {xs : List Pivot} {p : Pivot}
    (ord : xs.Pairwise (fun u v => u.index < v.index))
    (distinct : ∀ u ∈ xs, p.index ≠ u.index) :
    (insertByIndex p xs).Pairwise (fun u v => u.index < v.index) := by
  induction xs with
  | nil => simp [insertByIndex]
  | cons u xs ih =>
    rw [insertByIndex]
    obtain ⟨hu,rest⟩ := List.pairwise_cons.mp ord
    split
    · next lt =>
      apply List.pairwise_cons.mpr
      refine ⟨fun v hv => ?_,ord⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact lt
      · exact lt.trans (hu v hv)
    · next ge =>
      refine List.pairwise_cons.mpr
        ⟨fun v hv => ?_, ih rest (fun v hv => distinct v (List.mem_cons_of_mem _ hv))⟩
      rcases (mem_insertByIndex ..).mp hv with rfl | hv
      · exact lt_of_le_of_ne (le_of_not_gt ge) (distinct _ List.mem_cons_self).symm
      · exact hu v hv

private theorem ordered_zip {xs : List Pivot}
    (ord : xs.Pairwise (fun u v => u.index < v.index)) :
    (xs.zip xs.tail).all (fun (a, b) => a.index < b.index) = true := by
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    obtain ⟨hu,rest⟩ := List.pairwise_cons.mp ord
    cases xs with
    | nil => rfl
    | cons v vs =>
      simpa [hu v List.mem_cons_self] using ih rest

private structure Leading (m h : ℕ) [NeZero m] (rs : Echelon) : Prop extends PivotBasis m h rs where
  sorted : rs.toList.Pairwise (fun u v => u.index < v.index)
  zero : ∀ u ∈ rs.toList, ∀ j : Fin h, j.val < u.index → rowPrefix m h u.row j = 0

private theorem Leading.insert {rs : Echelon} (old : Leading m h rs) (v : Column)
    (hv : h ≤ v.size) (red : (ValueField.ofOrder m).ReducedColumn v) :
    ∃ out, insertColumn (.ofOrder m) h rs v = .ok out ∧ Leading m h out := by
  let f := ValueField.ofOrder m
  obtain ⟨out,run,correct,_⟩ := old.toPivotBasis.insert (invertsPivots m) v hv red
  refine ⟨out,run,?_⟩
  let w := rs.foldl (eliminate f) v
  have hw : h ≤ w.size := fold_height rs old.pivots hv
  cases find : (w.extract 0 h).findIdx? (!·.isEmpty) with
  | none =>
    simp only [insertColumn, ← show w = rs.foldl (eliminate (.ofOrder m)) v from rfl, find, pure,
      Except.pure, Except.ok.injEq] at run
    subst out
    exact old
  | some i =>
    obtain ⟨bound,nonempty,prior⟩ := Array.findIdx?_eq_some_iff_getElem.mp find
    have hi : i < h := lt_of_lt_of_le bound Array.size_extract_le
    have iw := lt_of_lt_of_le hi hw
    have nz : w[i]! ≠ [] := by
      simpa [getElem!_pos, iw, List.isEmpty_iff] using nonempty
    have reduced : f.ReducedColumn w := by
      apply Array.foldl_induction (as := rs) (f := eliminate f)
        (fun _ (b : Column) => f.ReducedColumn b) red
      intro j b hb
      exact hb.eliminate (ValueField.lower_length_pos m)
        (old.canonical _ (Array.getElem_mem j.isLt))
    obtain ⟨c,inv,_,unit⟩ := invertsPivots m _ (reduced.getElem! i) nz
    let p : Pivot := ⟨i,w.map (f.mul c)⟩
    have hp : h ≤ p.row.size := by simpa [p] using hw
    have eq : out = orderPivots (rs.map (clearPivot m p)) p := by
      symm
      apply Except.ok.inj
      rw [← run]
      simp only [insertColumn, ← show w = rs.foldl (eliminate (.ofOrder m)) v from rfl,
        find, inv, bind,
        Except.bind, pure, Except.pure]
      rfl
    have fresh (u : Pivot) (hu : u ∈ (rs.map (clearPivot m p)).toList) :
        p.index ≠ u.index := by
      rw [Array.toList_map] at hu
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
      change i ≠ t.index
      intro e
      have ht' : cyclotomicValue m w[t.index]! = 0 :=
        residual_zero_at rs old.pivots hv t ht
      rw [← e] at ht'
      simp [ht'] at unit
    have sorted : (rs.map (clearPivot m p)).toList.Pairwise
        (fun u v => u.index < v.index) := by
      rw [Array.toList_map, List.pairwise_map]
      exact old.sorted
    have order := ordered_insert sorted fresh
    have exactOrder : out.toList = insertByIndex p (rs.map (clearPivot m p)).toList := by
      rw [eq, orderPivots, ite_eq_left (ordered_zip order), List.toList_toArray]
    refine ⟨correct, exactOrder.symm ▸ order, ?_⟩
    rw [exactOrder]
    have initial (j : Fin h) (hj : j.val < p.index) : rowPrefix m h p.row j = 0 := by
      have hji : j.val < i := hj
      have empty : w[j.val]! = [] := by
        simpa [getElem!_pos, j.isLt.trans_le hw, List.isEmpty_iff] using prior j.val hji
      simp [rowPrefix, p, f, getElem!_pos, j.isLt.trans_le hw, ValueField.eval_mul,
        show w[j.val] = [] by simpa [getElem!_pos, j.isLt.trans_le hw] using empty]
    intro t ht j hj
    rcases (mem_insertByIndex ..).mp ht with rfl | ht
    · exact initial j hj
    rw [Array.toList_map] at ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    change j.val < u.index at hj
    rw [clearPivot]
    dsimp only
    rw [eliminate_apply (old.pivots.height u hu) hp hi, old.zero u hu j hj]
    by_cases lt : j.val < p.index
    · rw [initial j lt,mul_zero,sub_zero]
    · rw [old.zero u hu _ (lt_of_le_of_lt (le_of_not_gt lt) hj), zero_mul, sub_zero]

variable {N k a d : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}

private theorem Leading.first {rs : Echelon} (lead : Leading m (d + 1) rs)
    (size : rs.size = finrank ℂ (cuspFormsWithCharacter k χ)) (pos : 0 < rs.size)
    (sub : pivotSpan m (d + 1) rs.toList ≤ LinearMap.range
      ((prefixMap (k := k) χ (d + 1)).comp (cuspToModFormCharSpace (k : ℤ) χ.toUnitHom))) :
    (pivotDegrees d rs)[0]! = 1 := by
  let C := cuspToModFormCharSpace (k : ℤ) χ.toUnitHom
  let L := (prefixMap (k := k) χ (d+1)).comp C
  have all : pivotSpan m (d+1) rs.toList = LinearMap.range L :=
    Submodule.eq_of_le_of_finrank_le sub
      ((LinearMap.finrank_range_le L).trans (size.symm.trans lead.rank).le)
  let p := rs[0]
  have hp : p ∈ rs.toList := Array.getElem_mem_toList pos
  have hi := lead.pivots.index p hp
  have first : ∀ t ∈ rs.toList, p.index ≤ t.index := by
    have sorted := lead.sorted
    have eq : rs.toList = p :: rs.toList.tail := by
      symm
      have ne := List.ne_nil_of_length_pos (show 0 < rs.toList.length by
        rw [Array.length_toList]; exact pos)
      simpa only [List.head_eq_getElem,Array.getElem_toList] using List.cons_head_tail ne
    rw [eq] at sorted ⊢
    intro t ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_rfl
    · exact ((List.pairwise_cons.mp sorted).1 t ht).le
  obtain ⟨g,hg⟩ := sub (Submodule.subset_span ⟨p,hp,rfl⟩)
  have value (F : cuspFormsWithCharacter k χ) (i : Fin (d+1)) :
      L F i = (qExpansion 1 F.val).coeff i.val := by
    rw [show L F = prefixMap (k := k) χ (d+1) (C F) from rfl, prefixMap_apply]
    simp only [C,coe_cuspToModFormCharSpace,ModularFormClass.coe_modularForm]
  have one : (qExpansion 1 g.val).coeff p.index = 1 := by
    rw [← show L g ⟨p.index,hi⟩ = _ from value g ⟨p.index,hi⟩]
    exact (congrFun hg _).trans (lead.pivots.monic _ hp)
  have nz : p.index ≠ 0 := by
    intro e
    rw [e, CuspFormClass.qExpansion_coeff_zero _ one_pos
      (TauCeti.one_mem_strictPeriods_Gamma1_map N)] at one
    exact zero_ne_one one
  have le : p.index ≤ 1 := by
    by_contra! lt
    let i : Fin (d+1) := ⟨1,lt.trans hi⟩
    have vanishes : pivotSpan m (d+1) rs.toList ≤
        LinearMap.ker (LinearMap.proj i : (Fin (d+1) → ℂ) →ₗ[ℂ] ℂ) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,rfl⟩
      exact LinearMap.mem_ker.mpr (lead.zero t ht i (lt.trans_le (first _ ht)))
    let f := heckeRingHomCuspCharSpace (k : ℤ) χ.toUnitHom
      (heckeTCompositeGamma0 N p.index) g
    have eq : L f i = 0 := LinearMap.mem_ker.mp
      (vanishes (all.symm ▸ (show L f ∈ LinearMap.range L from ⟨f,rfl⟩)))
    rw [value] at eq
    have he := qExpansion_coeff_heckeRingHomCuspCharSpace_heckeTCompositeGamma0_of_coprime
      nz g (Nat.coprime_one_left _)
    rw [one_mul,one] at he
    exact zero_ne_one (eq.symm.trans he)
  have eq : rs[0].index = 1 := show p.index = 1 by omega
  change rs[0].index < d+1 at hi
  simp [pivotDegrees,getElem!_pos,pos,eq,show 1 ≤ d by omega]

private theorem targets_leading {ts : Tables} {p dim : ℕ} {P : ProductColumn → Prop}
    {reader : ColumnReader (.ofOrder m ts)} (total : reader.Total)
    (s : Span (.ofOrder m ts) d P) (cache : FourierCache (.ofOrder m ts)) :
    ∃ out cache', cuspTargets (.ofOrder m ts) reader k p d dim s 0
      ⟨#[], by simp [TargetRows]⟩ cache = .ok (out, cache') ∧ Leading m (d + 1) out.val := by
  apply cuspTargets_induction total s 0 ⟨#[], by simp [TargetRows]⟩
    (fun _ rs => Leading m (d + 1) rs) ⟨PivotBasis.empty, by simp, by simp⟩
    (fun _ _ _ old _ => old)
  intro i is rs old _
  let ctx := FourierContext.ofOrder m ts
  let v := differenceRow k p
    (columnReference ctx s.terms[i] d p) (columnReference ctx s.terms[i] d 1)
  have len : d+1 ≤ v.size := by simp [v,differenceRow]
  have canon := differenceRow_reduced (columnReference_reduced m ts s.terms[i] d p)
    (columnReference_reduced m ts s.terms[i] d 1) k p
  have entry : s.columns[i.val]! = columnReference ctx s.terms[i] d 1 := by
    simp [s.columns_eq, getElem!_pos, i.isLt, ctx]
  rw [entry]
  exact old.insert v len canon

private theorem target_first {p : ℕ+} {ts : Tables} {target : Character}
    (present : target.Presents χ) (order : target.order ∣ m)
    (hk : 2 ≤ k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (s : Span (.ofOrder m ts) d (Admissible N k m p ts target)) {rs : Echelon}
    (hr : TargetRows (.ofOrder m ts) k p d s.terms rs)
    (lead : Leading m (d + 1) rs) (size : rs.size = finrank ℂ (cuspFormsWithCharacter k χ))
    (pos : 0 < rs.size) : (pivotDegrees d rs)[0]! = 1 := by
  let b : BasisData := ⟨N,k,target.label.2,d,m,s.terms,#[],#[]⟩
  let : NeZero b.fieldOrder := (inferInstance : NeZero m)
  have meta' : Metadata N k m p ts target s.terms :=
    ⟨order, fun c hc => (s.admissible c hc).1, fun c hc => (s.admissible c hc).2⟩
  let model := modelsOfMetadata (b := b) (k := k) present (by omega) rfl hp hs meta'
  let C := cuspToModFormCharSpace (k : ℤ) χ.toUnitHom
  let L := prefixMap (k := k) χ (d+1)
  let S := LinearMap.range (L.comp C)
  have source (w) (hw : DifferenceSource (.ofOrder m ts) k p d s.terms w) :
      RowIn m (d+1) S w := by
    obtain ⟨c,hc,rfl⟩ := hw
    refine ⟨by simp [differenceRow], ?_⟩
    obtain ⟨g,hg⟩ := splitHeckeDifference_mem_range hp hs (by omega : 0 < k) (model.F c)
    refine ⟨g,?_⟩
    change L (C g) = _
    rw [show C g = _ from hg, map_sub, map_smul]
    ext i
    have hi : i.val < d + 1 := i.isLt
    have ho := model.ordinary c hc d i
    have ht := model.hecke c hc i
    change L (splitHeckeColumn hp (model.F c)) i -
      (1 + ((p : ℕ) : ℂ) ^ (k-1)) * L (model.F c) i = _
    rw [show L (splitHeckeColumn hp (model.F c)) i = _ from prefixMap_apply ..,
      show L (model.F c) i = _ from prefixMap_apply .., ← ht, ← ho]
    simp [b,differenceRow,getElem!_pos,columnReference_size,hi,eval_addVal,Poly.val_scale]
    ring
  apply lead.first size pos
  apply Submodule.span_le.mpr
  rintro _ ⟨r,hmem,rfl⟩
  exact ((hr _ (Array.mem_toList_iff.mp hmem)).rowIn source).2

private theorem bind_ok {ctx : FourierContext} {α β : Type} {x : SearchM ctx α}
    {f : α → SearchM ctx β} {z : FourierCache ctx} {out}
    (eq : StateT.bind x f z = .ok out) : ∃ a z', f a z' = .ok out := by
  cases h : x z with
  | error => simp [StateT.bind,h,bind,Except.bind] at eq
  | ok v =>
    obtain ⟨a,z'⟩ := v
    exact ⟨a,z',by simpa only [StateT.bind,h,bind,Except.bind] using eq⟩

private theorem stage_first {p : ℕ+} {ts : Tables} {target : Character}
    (present : target.Presents χ) (order : target.order ∣ m)
    (hk : 2 ≤ k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (terms : Array ProductColumn) (valid : ∀ c ∈ terms, Admissible N k m p ts target c)
    (widen : Bool)
    {s : Span (.ofOrder m ts) d (Admissible N k m p ts target)}
    {xs rs cert cache}
    (run : searchStage (.ofOrder m ts) (fun c l q => checkedFourierColumn _ c l q) k p d
      (finrank ℂ (cuspFormsWithCharacter k χ)) terms widen false _ valid (fun _ h => h.translate)
      {} = .ok (.found s xs rs cert, cache))
    (pos : 0 < finrank ℂ (cuspFormsWithCharacter k χ)) :
    (pivotDegrees d rs)[0]! = 1 := by
  let ctx := FourierContext.ofOrder m ts
  let dim := finrank ℂ (cuspFormsWithCharacter k χ)
  let read : ColumnReader ctx := fun c l q => checkedFourierColumn _ c l q
  have total : read.Total := checkedFourierColumn_total _
  obtain ⟨kept,c1,hk',_⟩ := extend_complete (invertsPivots m) ts d terms valid {} total
  obtain ⟨targets,c2,ht,lead⟩ := targets_leading (k := k) (p := p) (dim := dim) total kept.val c1
  dsimp only [read,ctx,dim] at hk' ht
  have liftNone {α : Type} (z : FourierCache ctx) :
      (liftM (Except.ok (ε := String) (none : Option α)) : SearchM ctx _) z = .ok (none,z) := rfl
  have liftErr {α : Type} (e : String) (z : FourierCache ctx) :
      (liftM (Except.error (α := α) e) : SearchM ctx α) z = .error e := rfl
  by_cases count : targets.val.size = finrank ℂ (cuspFormsWithCharacter k χ)
  · cases eq : coordinates? kept.val targets with
    | error e =>
      simp only [searchStage,bind,StateT.bind,Except.bind,hk',ht,count,dite_true,eq,liftErr] at run
      cases run
    | ok o =>
      cases o with
      | some co =>
        obtain ⟨_,_,e⟩ := searchStage_found_of_coordinates _ _ _ _ _ _ valid widen false
          (fun _ h => h.translate) _ _ _ _ _ hk' ht count (by rw [eq]; rfl)
        cases e.symm.trans run
        exact target_first present order hk hp hs kept.val targets.property lead count
          (count.symm ▸ pos)
      | none =>
        simp only [searchStage,bind,StateT.bind,Except.bind,hk',ht,count,dite_true,eq,liftNone,
          Bool.not_false,ite_true,beq_iff_eq] at run
        split at run
        · cases run
        · obtain ⟨_,_,h⟩ := bind_ok run
          cases h
  · simp only [searchStage,bind,StateT.bind,Except.bind,hk',ht,count,dite_false,
      Bool.not_false,ite_true,beq_iff_eq,ite_false] at run
    split at run
    · cases run
    · obtain ⟨_,_,h⟩ := bind_ok run
      cases h

private theorem catalogue_first {p : ℕ+} {ts : Tables} {target : Character}
    (present : target.Presents χ) (order : target.order ∣ m)
    (hk : 2 ≤ k) (hp : (p : ℕ).Prime) (hs : ((p : ℕ) : ZMod N) = 1)
    (products : Array {c // Admissible N k m p ts target c})
    (singles pairs : Unit → Array {c // Admissible N k m p ts target c})
    (widen : Bool)
    {s : Span (.ofOrder m ts) d (Admissible N k m p ts target)}
    {xs rs cert cache}
    (run : searchCatalogueStage (.ofOrder m ts) (fun c l q => checkedFourierColumn _ c l q)
      k p d (finrank ℂ (cuspFormsWithCharacter k χ)) products singles widen false
      (fun _ h => h.translate) (some pairs) {} = .ok (.found s xs rs cert, cache))
    (pos : 0 < finrank ℂ (cuspFormsWithCharacter k χ)) :
    (pivotDegrees d rs)[0]! = 1 := by
  simp only [searchCatalogueStage,StateT.run] at run
  split at run
  · next _ _ hs' =>
    cases run
    exact stage_first present order hk hp hs _ _ _ hs' pos
  split at run
  · cases run
  split at run
  · next _ _ hs' =>
    cases run
    exact stage_first present order hk hp hs _ _ _ hs' pos
  · exact stage_first present order hk hp hs _ _ _ run pos

private theorem forIn_result {α β γ : Type} {xs : List α}
    {init : β} {step : α → β → Except String (ForInStep β)}
    {finish : β → Except String γ} {z : γ}
    (ok : (forIn xs init step >>= finish) = .ok z)
    (miss : finish init ≠ .ok z)
    (advance : ∀ x s t, finish s ≠ .ok z → step x s = .ok (.yield t) → finish t ≠ .ok z) :
    ∃ x s t, step x s = .ok (.done t) ∧ finish t = .ok z := by
  induction xs generalizing init with
  | nil => exact (miss ok).elim
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    cases h : step x init with
    | error => rw [h] at ok; cases ok
    | ok ans =>
      rw [h] at ok
      cases ans with
      | done t => exact ⟨x,init,t,h,ok⟩
      | yield t => exact ih ok (advance x _ _ miss h)

private theorem find_first {target : Character} {cs : Thunk (Array Character)}
    (present : target.Presents χ) (ord : 0 < target.order)
    (hk : 2 ≤ k) (hne : N ≠ 1) (prefer : Bool)
    (pos : 0 < finrank ℂ (cuspFormsWithCharacter k χ))
    {out : Found N k a d (finrank ℂ (cuspFormsWithCharacter k χ)) cs.get target}
    (run : findProducts N k a d (finrank ℂ (cuspFormsWithCharacter k χ))
      (NeZero.ne N) false prefer cs target ord = .ok out) :
    out.pivots[0]! = 1 := by
  let p := Nat.find (Nat.exists_prime_gt_modEq_one N (NeZero.ne N))
  have hp : p.Prime ∧ N < p ∧ p ≡ 1 [MOD N] :=
    Nat.find_spec (Nat.exists_prime_gt_modEq_one N (NeZero.ne N))
  have split : (p : ZMod N) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff p 1 N).mpr hp.2.2
  unfold findProducts at run
  simp only [pos.ne', hne, false_and, dite_false] at run
  split at run
  · cases run
  · next cat prim =>
    simp only [pure_bind] at run
    cases e : fieldOrders cs.get target.order ord with
    | mk exponent orders =>
      rw [e] at run
      obtain ⟨order,state,t,got,finished⟩ := forIn_result run (by intro h; cases h)
        (by
          intro x s t _ step
          simp only [StateT.run,bind,Except.bind] at step
          split at step
          · cases step
          · next pair h =>
            obtain ⟨stage,z⟩ := pair
            cases stage <;> cases step
            intro eq
            cases eq)
      dsimp only [StateT.run] at got
      generalize prodEq : (@ite (Array {c // Admissible N k order.val p cat.tables target c})
        ((prefer && decide (k ≥ 4)) = true) _ _ _) = products at got
      let : NeZero order.val := ⟨order.property.1.ne'⟩
      simp only [bind, Except.bind] at got
      split at got
      · cases got
      · next pair h =>
        obtain ⟨stage,z⟩ := pair
        cases stage with
        | widen => cases got
        | found s xs rs cert =>
          cases got
          cases finished
          exact catalogue_first (p := ⟨p,hp.1.pos⟩) present order.property.2 hk hp.1 split
            products _ _ _ h pos

omit [NeZero N] in
private theorem basis_first {prefer : Bool} {b : BasisData} (hne : N ≠ 1)
    (run : basis N k a false prefer = .ok b) (pos : 0 < b.coordinates.size) :
    b.pivotRows[0]! = 1 := by
  obtain ⟨hn,hk,_⟩ := basis_ok_parameters run
  let : NeZero N := ⟨hn⟩
  unfold basis searchBasis at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run
  next => contradiction
  next chars c ht =>
    obtain ⟨χ,present⟩ := TargetLaws.exists_character (l := (N,a)) (lookupTarget_laws ht)
    have hd := dimension_eq_finrank present hk
    cases hf : findProducts N k a (k * ⌊CharacterDimension.indexTerm N⌋₊ / 12)
        (finrank ℂ (cuspFormsWithCharacter k χ)) hn false prefer chars c
        (lookupTarget_laws ht).2.1 with
    | error => simp [hd,hf,bind,Except.bind] at run
    | ok out =>
      simp only [hd,hf,bind,Except.bind,pure,Except.pure,Functor.map,Except.map,
        Except.ok.injEq] at run
      subst b
      apply find_first present _ hk hne prefer _ hf
      rwa [← out.count]

omit [NeZero N] in
private theorem form_pivot {prefer : Bool} {b : BasisData}
    (run : basis N k a false prefer = .ok b) (i j : Fin b.coordinates.size) :
    (qExpansion 1 (b.form (factorCharacters N a) j)).coeff b.pivotRows[i.val]! =
      if i = j then 1 else 0 := by
  obtain ⟨_,_,level,_⟩ := basis_ok_parameters run
  obtain ⟨cs,c,lookup,cert⟩ := basis_ok_prefixes run
  rcases cert with empty | ⟨tables,ind,p,prim,hm,hp,hs,laws,cert⟩
  · exact Fin.elim0 (Fin.cast empty j)
  let : NeZero b.fieldOrder := ⟨hm⟩
  rw [level] at prim
  let ctx := FourierContext.ofOrder b.fieldOrder tables
  let S := (⊤ : Submodule ℂ (Fin (b.sturmBound+1) → ℂ))
  have source (w) (hw : DifferenceSource ctx b.weight p b.sturmBound b.products w) :
      RowIn b.fieldOrder (b.sturmBound+1) S w := by
    obtain ⟨c,_,rfl⟩ := hw
    exact ⟨by simp [differenceRow],Submodule.mem_top⟩
  obtain ⟨⟨length,_⟩,pivots⟩ := cert.sound source j
  obtain ⟨bound,entry⟩ := pivots i
  let row := coordinatePrefix (.ofOrder b.fieldOrder) (b.sturmBound+1)
    (b.products.map fun c => columnReference ctx c b.sturmBound 1) b.coordinates[j]
  change row.size = b.sturmBound + 1 at length
  have form := (form_prefix_of_basis run (some b.sturmBound) j).trans
    (selectedPrefix_eq_reference run lookup prim b.sturmBound j)
  simp only [Option.getD_some,referenceRows,getElem!_pos,Array.size_map,j.isLt,
    Array.getElem_map] at form
  change first_coeffs (b.sturmBound+1) _ =
    (row.extract 0 (b.sturmBound+1)).toList.map _ at form
  change cyclotomicValue b.fieldOrder row[b.pivotRows[i.val]!]! = _ at entry
  have mem : b.pivotRows[i.val]! < row.size := length.symm ▸ Nat.lt_succ_of_le bound
  rw [getElem!_pos row _ mem] at entry
  have eq := coeff_of_prefix form _ (Nat.lt_succ_of_le bound)
  simp only [List.getElem_map, Array.getElem_toList, Array.getElem_extract, Nat.zero_add] at eq
  exact eq.trans entry

/-- The first coefficient of the ordinary selector at nontrivial level. A valid
index into a returned prefix suffices, without a separate run equation. -/
public theorem selectedPrefix_coeff_one {N k a j : ℕ} {prefer : Bool} {last : Option ℕ}
    (hne : N ≠ 1) (h : 1 < (selectedPrefix N k a last false prefer j).length) :
    (selectedPrefix N k a last false prefer j)[1] = if j = 0 then 1 else 0 := by
  have valid : j < (selectedRows N k a last false prefer).size := by
    by_contra invalid
    simp [selectedPrefix,invalid,show (default : Column) = #[] from rfl] at h
  rw [selectedRows_size] at valid
  cases run : basis N k a false prefer with
  | error =>
    simp [selectedData, run, Except.toOption,
      show (default : BasisData).coordinates = #[] from rfl] at valid
  | ok b =>
    have hj : j < b.coordinates.size := by simpa [selectedData,run,Except.toOption] using valid
    let i : Fin b.coordinates.size := ⟨0,by omega⟩
    let t : Fin b.coordinates.size := ⟨j,hj⟩
    have pivot := form_pivot run i t
    change (qExpansion 1 (b.form (factorCharacters N a) t)).coeff b.pivotRows[0]! = _ at pivot
    rw [basis_first hne run (by omega)] at pivot
    have form := form_prefix_of_basis run last t
    have bound : 1 < last.getD b.sturmBound + 1 := by
      have eq := congrArg List.length form
      rw [first_coeffs_length] at eq
      exact eq.symm ▸ h
    simpa only [i,t,Fin.ext_iff,eq_comm (a := 0) (b := j)] using
      (coeff_of_prefix form 1 bound).symm.trans pivot

end WeightTwoCusps.Eisenstein.CuspBasis.Search
