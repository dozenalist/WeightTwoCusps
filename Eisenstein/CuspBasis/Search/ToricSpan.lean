module

public import Eisenstein.CuspBasis.Search.ToricFactors
public import Eisenstein.CuspBasis.Search.ToricProjection
import all Eisenstein.CuspBasis.Search.ToricFactors

/-! # The toric spanning statement in the normalization of the ordinary search

`ToricExpansion` records the content of Borisov–Gunnells Theorem 5.10
before passage to character eigenspaces. The residue-class description uses
positive Fourier coefficients, so each holomorphic generator carries its
actual constant term.
-/

public noncomputable section
open CongruenceSubgroup UpperHalfPlane
namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

variable {N : ℕ} [NeZero N]
local notation "Forms" => ModularForm (Gamma1 N)
local notation "Char" => ((ZMod N)ˣ →* ℂˣ)

/-- Holomorphic forms with the signed divisor-sum expansion of a toric generator. -/
def toricForms (N : ℕ) (k : ℕ+) : Set (ModularForm (Gamma1 N) (k : ℕ)) :=
  {F | ∃ (g L : ℕ+) (_ : (g : ℕ) * L = N) (u : (ZMod (L : ℕ))ˣ),
    ∀ n : ℕ+, (qExpansion 1 F).coeff n =
      progressionCoeff k (g * (L : ℕ)) (g * (u : ZMod (L : ℕ)).val) n +
        (-1 : ℂ) ^ (k : ℕ) * progressionCoeff k (g * (L : ℕ))
          (g * ((-u : (ZMod (L : ℕ))ˣ) : ZMod (L : ℕ)).val) n}

private theorem progressionCoeff_congr (k : ℕ+) {N a b : ℕ} (h : a ≡ b [MOD N]) (n : ℕ) :
    progressionCoeff k N a n = progressionCoeff k N b n := by
  unfold progressionCoeff
  apply Finset.sum_congr rfl
  intro d _
  by_cases hd : d ≡ a [MOD N]
  · rw [ite_eq_left hd, ite_eq_left (hd.trans h)]
  · rw [ite_eq_right hd, ite_eq_right (fun e => hd (e.trans h.symm))]

/-- The residue formulation of the paper includes the zero and all nonunit classes. -/
theorem mem_toricForms_of_residue {N : ℕ} [NeZero N] (k : ℕ+) (a : ZMod N)
    (F : ModularForm (Gamma1 N) (k : ℕ))
    (h : ∀ n : ℕ+, (qExpansion 1 F).coeff n = progressionCoeff k N a.val n +
      (-1 : ℂ) ^ (k : ℕ) * progressionCoeff k N (-a).val n) : F ∈ toricForms N k := by
  let g : ℕ+ := ⟨a.val.gcd N, Nat.gcd_pos_of_pos_right _ (NeZero.pos N)⟩
  have gd : (g : ℕ) ∣ N := Nat.gcd_dvd_right ..
  have ga : (g : ℕ) ∣ a.val := Nat.gcd_dvd_left ..
  let L : ℕ+ := ⟨N / g, Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) gd) g.pos⟩
  have lev : (g : ℕ) * L = N := Nat.mul_div_cancel' gd
  have cop : (a.val / g).Coprime (L : ℕ) := Nat.coprime_div_gcd_div_gcd g.pos
  let u := ZMod.unitOfCoprime (a.val / g) cop
  have pos : (g : ℕ) * (u : ZMod (L : ℕ)).val ≡ a.val [MOD N] := by
    have e : (u : ZMod (L : ℕ)).val ≡ a.val / g [MOD (L : ℕ)] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (by rw [ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime])
    simpa [lev, Nat.mul_div_cancel' ga] using e.mul_left' (g : ℕ)
  have cancel : ((u : ZMod (L : ℕ)).val + ((-u : (ZMod (L : ℕ))ˣ) : ZMod (L : ℕ)).val)
      ≡ 0 [MOD (L : ℕ)] := (ZMod.natCast_eq_natCast_iff ..).mp (by simp)
  have scaled := cancel.mul_left' (g : ℕ)
  rw [lev, Nat.mul_add, Nat.mul_zero] at scaled
  have pn := (ZMod.natCast_eq_natCast_iff ..).mpr pos
  have both := (ZMod.natCast_eq_natCast_iff ..).mpr scaled
  rw [Nat.cast_add, pn, ZMod.natCast_zmod_val, Nat.cast_zero] at both
  have neg : (g : ℕ) * ((-u : (ZMod (L : ℕ))ˣ) : ZMod (L : ℕ)).val ≡ (-a).val [MOD N] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by rw [ZMod.natCast_zmod_val]; linear_combination both)
  refine ⟨g, L, lev, u, fun n => ?_⟩
  rw [lev, progressionCoeff_congr k pos, progressionCoeff_congr k neg, h]

private def atIntWeight (A : ∀ k : ℕ+, Set (Forms (k : ℕ))) (w : ℤ) : Set (Forms w) :=
  {F | ∃ (k : ℕ+) (hw : ((k : ℕ) : ℤ) = w), ∃ f ∈ A k, (hw ▸ f) = F}

/-- Analytic factor family of the ordinary search needed for the toric theorem.
Each member has one primitive weighted-divisor character and a trivial other
character, and is taken in its actual diamond eigenspace. -/
def primitiveCharacterFactors (w : ℤ) (χ : Char) : Set (Forms w) :=
  atIntWeight (primitiveFactors N) w ∩ modFormCharSpace w χ

/-- Definition 2.5 for a holomorphic cusp form, after elimination of quasimodular terms
in the proof of Theorem 5.10. This proposition makes no reference to the selector. -/
def ToricExpansion {k : ℤ} (F : Forms k) : Prop :=
  let T := atIntWeight (toricForms N)
  F ∈ Submodule.span ℂ (T k ∪ {f | ∃ (w v : ℤ) (hw : w + v = k), 0 < w ∧ 0 < v ∧
    ∃ a ∈ T w, ∃ b ∈ T v, (hw ▸ a.mul b) = f})

private theorem primitiveFactor_mem_eigenspace {k : ℕ+} {F : Forms (k : ℕ)}
    (hF : F ∈ primitiveFactors N k) : ∃ η : Char, F ∈ modFormCharSpace (k : ℕ) η := by
  obtain ⟨f, φ, t, prim, hpar, level, eq⟩ := hF
  let R := productFactorRealization (N := N) (1 : DirichletCharacter ℂ 1) φ k t
    (by simpa only [one_mul] using level)
    (by simpa only [MulChar.one_apply isUnit_one.neg, one_mul] using hpar)
    DirichletCharacter.isPrimitive_one_level_one prim
  have e : F = R.val.val := DFunLike.ext' (eq.trans R.property.symm)
  exact ⟨_, e ▸ R.val.property⟩

/-- A toric expansion of a cusp form yields an ordinary expansion in the
primitive singles and complementary products of its own character. -/
theorem cusp_mem_ordinary_span_of_toricExpansion {k : ℤ} {χ : Char}
    (f : cuspFormCharSpace k χ) (h : ToricExpansion (cuspToModFormCharSpace k χ f).val) :
    (cuspToModFormCharSpace k χ f).val ∈
      Submodule.span ℂ (singleProductGenerators (primitiveCharacterFactors (N := N)) k χ) := by
  apply cusp_mem_singleProduct_span_of_factor_expansions (atIntWeight (toricForms N)) _
    _ (fun _ _ _ h => h.2) f h
  intro w F hF
  obtain ⟨k, rfl, G, hg, rfl⟩ := hF
  have hm : G ∈ Submodule.span ℂ (primitiveFactors N k) := by
    obtain ⟨g, L, rfl, u, cf⟩ := hg
    exact toricForm_mem_primitiveFactor_span k g u G cf
  refine Submodule.span_mono ?_ hm
  intro F hf
  obtain ⟨η, hη⟩ := primitiveFactor_mem_eigenspace hf
  exact Set.mem_iUnion.mpr ⟨η, ⟨k, rfl, F, hf, rfl⟩, hη⟩

end WeightTwoCusps.Eisenstein.CuspBasis.Search
