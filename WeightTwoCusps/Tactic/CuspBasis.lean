module

public import Lean.Elab.Tactic

/-!
# Shared syntax for constructing cusp bases and proving basis obligations

The product and eta tactics can be imported independently. They register
elaborators for the same syntax so that import order cannot hide either one.
-/

namespace WeightTwoCusps.Tactic

declare_syntax_cat cuspBasisFlag
syntax "+upper_triangular" : cuspBasisFlag
syntax "+integral" : cuspBasisFlag
syntax "+integer" : cuspBasisFlag

/-- Construct a basis, or prove a dimension, determinant or independence goal.
For an Eisenstein product basis, `(conrey := a)` identifies the target character
and `(membership := ...)` supplies a membership proof per generated vector. -/
syntax (name := cuspBasisTac) "cusp_basis" cuspBasisFlag*
  (atomic("(" &"conrey" ":=") num ")")? (atomic("(" &"membership" ":=") tacticSeq ")")? : tactic

end WeightTwoCusps.Tactic
