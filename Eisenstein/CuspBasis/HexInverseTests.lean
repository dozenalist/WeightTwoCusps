module

import Eisenstein.CuspBasis.HexInverse
public meta import Eisenstein.CuspBasis.HexInverse

/-! # Exact Fourier-minor inverse regression tests -/

namespace WeightTwoCusps.Eisenstein.CuspBasis

-- A rational row swap and a nonunit pivot.
#guard hexMinorInverse? [1] #[#[[], [2]], #[[1], []]] ==
    some #[#[[], [1]], #[[1/2], []]]

-- Over ℚ(i), the inverse of [[0,i],[1,1]] is [[i,1],[-i,0]].
#guard hexMinorInverse? [-1,0] #[#[[], [0,1]], #[[1], [1]]] ==
    some #[#[[0,1], [1]], #[[0,-1], []]]

#guard (hexMinorInverse? [-1,0] #[#[[1], [0,1]], #[[0,1], [-1]]]).isNone

#guard hexMinorInverse? [1] #[] == some #[]

-- Kernel-check the same nonreal identity in the actual complex embedding.
private abbrev a : Matrix (Fin 2) (Fin 2) Poly := !![[], [0,1]; [1], [1]]
private abbrev b : Matrix (Fin 2) (Fin 2) Poly := !![[0,1], [1]; [0,-1], []]

private theorem rootFour :
    ZMod.stdAddChar (1 : ZMod 4) ^ ([-1,0] : Poly).length = cyclotomicValue 4 [-1,0] :=
  checkedRoot (m := 4) [-1,0] [] [2] (by decide) (by decide +kernel)

#guard (certifiedMinorInverse? [-1,0] a).isSome

-- In ℚ(∛2), the inverse of the generator is its square divided by two.
private abbrev generator : Matrix (Fin 1) (Fin 1) Poly := !![[0,1]]

#guard ((certifiedMinorInverse? [2,0,0] generator).map (fun b => b.val 0 0)) == some [0,0,1/2]

example (i j : Fin 2) :
    ∑ t, cyclotomicValue 4 (b i t) * cyclotomicValue 4 (a t j) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j :=
  checkedDual [-1,0] rootFour b a (by decide +kernel) i j

end WeightTwoCusps.Eisenstein.CuspBasis
