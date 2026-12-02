module

public import Dimension.Character.Cyclotomic
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-! # Galois descent for diamond eigenspaces through rational Fourier expansions

The hypotheses are the upstream theorems
`CuspForm.exists_basis_gamma1_qCoeff_mem_range_ratCast` and
`ModularCurve.exists_ratCast_qExpansion_slash_of_mem_Gamma0` in
[fermats-last-theorem](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems).
Applying a field automorphism to basis coordinates acts coefficientwise on both
the forms and their diamond translates.
-/

@[expose] public noncomputable section
open scoped MatrixGroups ModularForm
open CongruenceSubgroup UpperHalfPlane

namespace WeightTwoCusps.CharacterDimension

variable {N : ℕ} [NeZero N] {k : ℤ}

/-- A rational Fourier basis with rational diamond translates gives equal
multiplicities for every pair of characters with the same kernel, in any weight. -/
theorem finrank_of_ker_eq_of_rational_diamonds
    {s : ℕ} (b : Module.Basis (Fin s) ℂ (CuspForm (Gamma1 N) k))
    (hb : ∀ i m, (qExpansion 1 (b i)).coeff m ∈ Set.range ((↑) : ℚ → ℂ))
    (hd : ∀ u i m, (qExpansion 1 (diamondOpCusp k u (b i))).coeff m ∈
      Set.range ((↑) : ℚ → ℂ))
    (α β : (ZMod N)ˣ →* ℂˣ) (hker : α.ker = β.ker) :
    Module.finrank ℂ (cuspFormCharSpace k α) = Module.finrank ℂ (cuspFormCharSpace k β) := by
  classical
  let S := CuspForm (Gamma1 N) k
  let Q (n : ℕ) := CuspForm.qExpansionCoeffₗ one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N) k n
  have qApply (n : ℕ) (f : S) : Q n f = (qExpansion 1 f).coeff n :=
    CuspForm.qExpansionCoeffₗ_apply _ _ _ _
  have extQ (x y : S) (h : ∀ n, Q n x = Q n y) : x = y :=
    CuspForm.qExpansion_injective one_pos (TauCeti.one_mem_strictPeriods_Gamma1_map N)
      (PowerSeries.ext fun n ↦ by simpa only [Q, CuspForm.qExpansionCoeffₗ_apply] using h n)
  let T (σ : ℂ ≃+* ℂ) (x : S) : S := ∑ i, σ (b.repr x i) • b i
  have evalT (σ : ℂ ≃+* ℂ) (L : S →ₗ[ℂ] ℂ)
      (hL : ∀ i, L (b i) ∈ Set.range ((↑) : ℚ → ℂ)) (x : S) :
      L (T σ x) = σ (L x) := by
    have h : L x = ∑ i, b.repr x i * L (b i) := by
      calc
        L x = L (∑ i, b.repr x i • b i) := congrArg L (b.sum_repr x).symm
        _ = _ := by simp only [map_sum, L.map_smul, smul_eq_mul]
    rw [h, map_sum]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨r, hr⟩ := hL i
    rw [← hr, map_ratCast]
  have evalQ (σ : ℂ ≃+* ℂ) (x : S) (n : ℕ) : Q n (T σ x) = σ (Q n x) :=
    evalT σ (Q n) (fun i ↦ by rw [qApply]; exact hb i n) x
  have evalD (σ : ℂ ≃+* ℂ) (x : S) (u : (ZMod N)ˣ) (n : ℕ) :
      Q n (diamondOpCusp k u (T σ x)) = σ (Q n (diamondOpCusp k u x)) := by
    have h := evalT σ ((Q n).comp (diamondOpCuspHom k u)) (fun i ↦ by
      rw [LinearMap.comp_apply, diamondOpCuspHom_apply, qApply]
      exact hd u i n) x
    simpa only [LinearMap.comp_apply, diamondOpCuspHom_apply] using h
  have eigT (σ : ℂ ≃+* ℂ) (a c : (ZMod N)ˣ →* ℂˣ)
      (hσ : ∀ u, σ (a u : ℂ) = (c u : ℂ)) (x : cuspFormCharSpace k a) :
      T σ x.val ∈ cuspFormCharSpace k c := by
    apply (mem_cuspFormCharSpace_iff k c _).mpr
    intro u
    apply extQ
    intro n
    rw [diamondOpCuspHom_apply, evalD, diamondOpCusp_apply_of_mem_cuspFormCharSpace k a u x.property]
    simp only [(Q n).map_smul, smul_eq_mul, map_mul, hσ, evalQ]
  obtain ⟨σ, hσ⟩ := exists_complex_aut_of_ker_eq α β hker
  have hσ' (u) : σ.symm (β u : ℂ) = (α u : ℂ) := σ.symm_apply_eq.mpr (hσ u).symm
  let e : cuspFormCharSpace k α ≃+ cuspFormCharSpace k β :=
    { toFun := fun x ↦ ⟨T σ x.val, eigT σ α β hσ x⟩
      invFun := fun y ↦ ⟨T σ.symm y.val, eigT σ.symm β α hσ' y⟩
      left_inv x := Subtype.ext (extQ _ _ fun n ↦ by rw [evalQ, evalQ, σ.symm_apply_apply])
      right_inv y := Subtype.ext (extQ _ _ fun n ↦ by rw [evalQ, evalQ, σ.apply_symm_apply])
      map_add' x y := Subtype.ext (extQ _ _ fun n ↦ by
        change Q n (T σ (x.val + y.val)) = Q n (T σ x.val + T σ y.val)
        rw [evalQ, map_add, map_add, map_add, evalQ, evalQ]) }
  refine congrArg Cardinal.toNat (rank_eq_of_equiv_equiv σ e σ.bijective fun z x ↦ ?_)
  apply Subtype.ext
  apply extQ
  intro n
  change Q n (T σ (z • x.val)) = Q n (σ z • T σ x.val)
  simp only [evalQ, (Q n).map_smul, smul_eq_mul, map_mul]

/-- The all-weight rational basis and rational slash theorems for `Γ₁(N)` suffice
for the same-kernel dimension hypothesis in intermediate-level descent. -/
theorem finrank_of_ker_eq_of_rational_qExpansion
    (hbasis : ∃ (s : ℕ) (b : Module.Basis (Fin s) ℂ (CuspForm (Gamma1 N) k)),
      ∀ i m, (qExpansion 1 (b i)).coeff m ∈ Set.range ((↑) : ℚ → ℂ))
    (hslash : ∀ (f : ModularForm (Gamma1 N) k),
      (∀ n : ℕ, ∃ r : ℚ, (qExpansion 1 f).coeff n = (r : ℂ)) →
      ∀ (g : SL(2, ℤ)), g ∈ Gamma0 N → ∀ n : ℕ,
        ∃ r : ℚ, (qExpansion 1 (⇑f ∣[k] g)).coeff n = (r : ℂ))
    (α β : (ZMod N)ˣ →* ℂˣ) (hker : α.ker = β.ker) :
    Module.finrank ℂ (cuspFormCharSpace k α) = Module.finrank ℂ (cuspFormCharSpace k β) := by
  obtain ⟨s, b, hb⟩ := hbasis
  refine finrank_of_ker_eq_of_rational_diamonds b hb ?_ α β hker
  intro u i m
  obtain ⟨g, hg⟩ := Gamma0Map_toHomUnits_surjective (N := N) u
  have hcoe : ⇑(CuspForm.toModularFormₗ (b i)) = ⇑(b i) :=
    funext (CuspForm.toModularFormₗ_apply (b i))
  have h := hslash (CuspForm.toModularFormₗ (b i)) (fun n ↦ by
    rw [hcoe]
    obtain ⟨r,hr⟩ := hb i n
    exact ⟨r, hr.symm⟩) g.val g.property m
  obtain ⟨r, hr⟩ := h
  rw [hcoe] at hr
  rw [coe_diamondOpCusp k u g hg]
  exact ⟨r, hr.symm⟩

end WeightTwoCusps.CharacterDimension

