module

public import Eisenstein.CuspBasis.Search.TargetTable
public import Eisenstein.CuspBasis.Search.LocalLogCoverage
import all Eisenstein.CuspBasis.Search

/-! # Identifying a supplied target without computing the product search -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The target character belongs to the supplied label whenever that label is valid. -/
public theorem isConrey_validTarget {N a : ℕ} [NeZero N] (ha : 0 < a) (bound : a ≤ N)
    (cop : a.Coprime N) : IsConrey a (targetCharacter N a) := by
  obtain ⟨cs, c, h⟩ := characterCatalogue_exists ha bound cop
  exact isConrey_targetCharacter (cs := cs) (c := c) h

end WeightTwoCusps.Eisenstein.CuspBasis.Search
