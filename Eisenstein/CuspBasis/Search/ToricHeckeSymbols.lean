module

public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Period.Hecke
public import TauCeti.NumberTheory.ModularForms.ModularSymbols.Manin
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Basic

/-! # Manin symbols indexed by bottom rows

The degree `w` is the weight minus two. These are the symbols in §3 of Borisov and Gunnells,
[Toric modular forms of higher weight](https://arxiv.org/abs/math/0203242).
-/

public noncomputable section
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup OnePoint MvPolynomial MulOpposite
open TauCeti TauCeti.ModularSymbols
open scoped MatrixGroups

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N w : ℕ}

private theorem lower_mul (N : ℕ) (g h : SL(2, ℤ)) :
    (fun i => ((g * h) 1 i : ZMod N)) = (fun i => (g 1 i : ZMod N)) ᵥ*
      (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h).val := by
  funext i
  simp [mul_apply, vecMul, dotProduct, Fin.sum_univ_two]

open Classical in
/-- The edge with endpoints `gα,gβ`, for a matrix `g` with prescribed lower row modulo
`N`. Pull the homogeneous coefficient back by `g⁻¹`. Degenerate rows give zero. -/
def maninEdge (N w : ℕ) (u : Fin 2 → ZMod N) (α β : OnePoint ℚ) :
    homogeneousSubmodule (Fin 2) ℂ w →ₗ[ℂ] ModularSymbols ℂ (Gamma1 N) w :=
  if h : ∃ g : SL(2, ℤ), (fun i => (g 1 i : ZMod N)) = u then
    let g := h.choose
    symbol (Gamma1 N) (mapGL ℚ g • α) (mapGL ℚ g • β) ∘ₗ binaryFormSLRep ℂ w g
  else 0

/-- Any lift of the same bottom row computes the same symbol. -/
theorem maninEdge_of_lift {u : Fin 2 → ZMod N} (g : SL(2, ℤ))
    (hg : (fun i => (g 1 i : ZMod N)) = u) (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    maninEdge N w u α β P =
      symbol (Gamma1 N) (mapGL ℚ g • α) (mapGL ℚ g • β) (binaryFormSLRep ℂ w g P) := by
  have h : ∃ g : SL(2, ℤ), (fun i => (g 1 i : ZMod N)) = u := ⟨g, hg⟩
  rw [maninEdge, dite_eq_left h]
  let t := h.choose * g⁻¹
  have ht : t ∈ Gamma1 N := by
    have same : (fun i => (t 1 i : ZMod N)) = (fun i => ((1 : SL(2, ℤ)) 1 i : ZMod N)) := by
      rw [show t = h.choose * g⁻¹ from rfl, lower_mul, h.choose_spec, ← hg, ← lower_mul,
        mul_inv_cancel]
    exact mem_Gamma1_iff.mpr ⟨Gamma0_mem.mpr (by simpa using congrFun same 0),
      by simpa using congrFun same 1⟩
  dsimp only [LinearMap.comp_apply]
  have eq : h.choose = t * g := by simp [t]
  rw [eq, map_mul, mul_smul, mul_smul, map_mul (binaryFormSLRep ℂ w), Module.End.mul_apply,
    symbol_mapGL_smul _ ht, binaryFormRep_binaryFormSLRep]

/-- Moving an edge is equivalent to acting on its row and homogeneous coefficient. -/
theorem maninEdge_mul (u : Fin 2 → ZMod N) (δ : SL(2, ℤ)) (α β : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    maninEdge N w u (mapGL ℚ δ • α) (mapGL ℚ δ • β) P =
      maninEdge N w (u ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ).val) α β
        (binaryFormRep ℂ w (op δ.val) P) := by
  by_cases h : ∃ g : SL(2, ℤ), (fun i => (g 1 i : ZMod N)) = u
  · obtain ⟨g, hg⟩ := h
    rw [maninEdge_of_lift g hg, maninEdge_of_lift (g * δ) (by rw [lower_mul, hg]),
      map_mul, mul_smul, mul_smul, map_mul, Module.End.mul_apply, binaryFormSLRep_binaryFormRep]
  · have no : ¬∃ g : SL(2, ℤ), (fun i => (g 1 i : ZMod N)) =
        u ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ).val := by
      rintro ⟨g, hg⟩
      apply h
      refine ⟨g * δ⁻¹, ?_⟩
      rw [lower_mul, hg, vecMul_vecMul]
      have eq : (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ).val *
          (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ⁻¹).val = 1 := by
        exact congrArg (fun x : SL(2, ZMod N) => x.val) (by rw [← map_mul,
          mul_inv_cancel, map_one] :
            SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ *
              SpecialLinearGroup.map (Int.castRingHom (ZMod N)) δ⁻¹ = 1)
      rw [eq, vecMul_one]
    rw [maninEdge, dite_eq_right h, maninEdge, dite_eq_right no]
    rfl

theorem maninEdge_add (u : Fin 2 → ZMod N) (α β γ : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) :
    maninEdge N w u α β P + maninEdge N w u β γ P = maninEdge N w u α γ P := by
  unfold maninEdge
  split
  · simp only [LinearMap.comp_apply, ← LinearMap.add_apply, symbol_add_symbol]
  · simp

@[simp]
theorem maninEdge_self (u : Fin 2 → ZMod N) (α : OnePoint ℚ)
    (P : homogeneousSubmodule (Fin 2) ℂ w) : maninEdge N w u α α P = 0 := by
  unfold maninEdge
  split <;> simp only [LinearMap.comp_apply, symbol_self, LinearMap.zero_apply]

/-- The Manin symbol `R(c,d)` of Definition 3.9. The polynomial `(cX + dY)^w`
uses the integral arguments, while the edge depends only on their residues. -/
def toricManinSymbol (N w : ℕ) (c d : ℤ) : ModularSymbols ℂ (Gamma1 N) w :=
  maninEdge N w ![(c : ZMod N), d] ∞ (0 : ℚ) (linearFormPow ℂ w d (-c))

/-- The plus period of `R(c,d)` with respect to a cusp form. -/
def toricManinPeriod {k : ℤ} [NeZero N] (hk : k = (w : ℤ) + 2)
    (f : CuspForm ((Gamma1 N).map (mapGL ℝ)) k) (c d : ℤ) : ℂ :=
  let L := periodMap ℂ (Gamma1 N) hk f
  (L (toricManinSymbol N w c d) + L (toricManinSymbol N w (-c) d)) / 2

end WeightTwoCusps.Eisenstein.CuspBasis.Search
