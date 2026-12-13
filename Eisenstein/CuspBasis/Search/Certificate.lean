module

public import Eisenstein.CuspBasis.Search.Fourier

/-! # Provenance of the Sturm rows used by the native search -/

@[expose] public section

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search


def differenceRow (k p : ℕ) (hecke ordinary : Column) : Column :=
  let scalar : ℚ := -((1 + p ^ (k - 1) : ℕ) : ℚ)
  hecke.zipWith (fun x y ↦ addVal x (Poly.scale scalar y)) ordinary

def DifferenceSource (ctx : FourierContext) (k p last : ℕ) (terms : Array ProductColumn)
    (v : Column) : Prop :=
  ∃ c ∈ terms, v = differenceRow k p (columnReference ctx c last p) (columnReference ctx c last 1)

def TargetRows (ctx : FourierContext) (k p last : ℕ) (terms : Array ProductColumn)
    (rows : Echelon) : Prop :=
  ∀ r ∈ rows, Generated ctx.field (last + 1) (DifferenceSource ctx k p last terms) r.row

theorem TargetRows.mono {ctx k p last a b rows} (hr : TargetRows ctx k p last a rows)
    (inc : ∀ c ∈ a, c ∈ b) : TargetRows ctx k p last b rows := by
  intro r h
  apply (hr r h).mono
  rintro v ⟨c, hc, hv⟩
  exact ⟨c, inc c hc, hv⟩

/-- Sparse columns use the same one-based product identifiers as GP. -/
abbrev Coordinates := Array (ℕ × Poly)

def addTerm (f : ValueField) (cols : Array Column) (v : Column)
    (term : ℕ × Poly) : Column :=
  match term.1 with
  | 0 => v
  | i + 1 => match cols[i]? with
    | none => v
    | some col => v.zipWith (fun x y ↦ addVal x (f.mul term.2 y)) col

/-- Evaluate the returned sparse expression against the already available short columns. -/
def coordinatePrefix (f : ValueField) (height : ℕ) (cols : Array Column) (x : Coordinates) :
    Column := x.foldr (fun term v ↦ addTerm f cols v term) (Array.replicate height [])

/-- The executable and the mathematical interpretation share the one-based convention. -/
def readProduct {V : Type*} [Zero V] (terms : Array ProductColumn) (F : ProductColumn → V) :
    ℕ → V
  | 0 => 0
  | i + 1 => (terms[i]?.map F).getD 0

def sparseCoordinates (width : Nat) (v : Column) : Coordinates :=
  ((List.finRange width).filterMap fun i =>
    if v[i.val]!.isEmpty then none else some (i.val + 1, v[i.val]!)).toArray

theorem sparseCoordinates_indices {w v t} (ht : t ∈ sparseCoordinates w v) :
    0 < t.1 ∧ t.1 ≤ w := by
  obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp (List.mem_toArray.mp ht)
  split at hi <;> try contradiction
  cases hi
  exact ⟨Nat.succ_pos _, i.isLt⟩

def pivotDegrees (last : Nat) (ts : Echelon) := ts.map (fun r => min r.index last)

/-- The first block of equations requires the combination to be in the cuspidal span.
The second prescribes its coefficients at the chosen pivot degrees. -/
def conditionColumn (f : ValueField) (ts : Echelon) (ps : Array Nat) (v : Column) : Column :=
  residual f ts v ++ ps.map (fun i => v[i]!)

def pivotTarget (h d j : Nat) : Column :=
  Array.replicate h [] ++ (Array.replicate d ([] : Poly)).set! j [1]

/-- Trace of the linear system that produced the coordinates, used only by the external proof. -/
def PrefixCertificate (ctx : FourierContext) (k p last : ℕ) (terms : Array ProductColumn)
    (xs : Array Coordinates) (pivots : Array ℕ) : Prop :=
  ∃ ts : Echelon, TargetRows ctx k p last terms ts ∧ pivots = pivotDegrees last ts ∧
    xs.size = ts.size ∧
    let cols := terms.map (fun c ↦ columnReference ctx c last 1)
    let equations := cols.map (conditionColumn ctx.field ts pivots)
    ∃ rs, coordinateRows ctx.field (last + 1 + pivots.size) equations = .ok rs ∧
      ∀ j : Fin xs.size, ∃ v, solveColumn ctx.field rs terms.size
        (pivotTarget (last+1) pivots.size j.val) = some v ∧ xs[j] = sparseCoordinates terms.size v

theorem PrefixCertificate.indices {ctx k p last terms xs ps}
    (cert : PrefixCertificate ctx k p last terms xs ps) (j : Fin xs.size) :
    ∀ t ∈ xs[j], 0 < t.1 ∧ t.1 ≤ terms.size := by
  obtain ⟨_, _, _, _, _, _, solved⟩ := cert
  obtain ⟨_, _, eq⟩ := solved j
  rw [eq]
  exact fun _ h => sparseCoordinates_indices h

end WeightTwoCusps.Eisenstein.CuspBasis.Search
