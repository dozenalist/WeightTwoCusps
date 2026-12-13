module

import Eisenstein.CuspBasis
import WeightTwoCusps.Basis
meta import Lean.Util.CollectAxioms
meta import Lean.Elab.Command

/-!
# Check the logical dependencies of the basis libraries

Run `lake env lean scripts/CheckBasisAxioms.lean` after the build. Check every
exported declaration in the project modules imported above, including their local
dimension and Fourier dependencies. The generated basis tests additionally
check the private declarations produced by the tactics.
-/

open Lean

set_option maxHeartbeats 10000000 in
-- Traverse all the compiled theorem dependency lists once.
run_cmd do
  let env ← getEnv
  let mut checked : Nat := 0
  let roots := [`Eisenstein, `WeightTwoCusps, `Dimension]
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless roots.any (·.isPrefixOf mod) do continue
    for name in env.header.moduleData[i]!.constNames do
      unless env.contains name do continue
      -- Imported theorem bodies can be hidden. Lean records their axiom
      -- dependencies when the defining module is compiled.
      for ax in ← collectAxioms name do
        unless allowed.contains ax do throwError "{name} in {mod} depends on {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No project declarations found"
  logInfo m!"Checked the axiom dependencies of {checked} declarations"
