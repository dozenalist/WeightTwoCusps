module

public import Eisenstein.CuspBasis.Search.Correctness
import all Eisenstein.CuspBasis.Search
import all Eisenstein.CuspBasis.Search.Characters
import all Eisenstein.CuspBasis.Search.CharacterCoverage
import all Eisenstein.CuspBasis.Search.LocalLogCoverage

/-! # The principal Conrey label at arbitrary level -/

namespace WeightTwoCusps.Eisenstein.CuspBasis.Search

/-- The unit label gives the principal character at every positive level. -/
public theorem isConrey_principal (N : ℕ) [NeZero N] :
    IsConrey 1 (1 : DirichletCharacter ℂ N) := by
  obtain ⟨cs,c,h⟩ := characterCatalogue_exists (n := N) (a := 1) one_pos (NeZero.pos N) (by simp)
  obtain ⟨χ,hχ⟩ := TargetLaws.exists_character (l := (N,1)) (characterCatalogue_laws h)
  suffices χ = 1 from ⟨cs,c,h,this ▸ hχ⟩
  unfold characterCatalogue at h
  split at h
  · next hN =>
      obtain ⟨rfl,_⟩ := hN
      exact Subsingleton.elim _ _
  · obtain ⟨f,hf⟩ := characterAt_exists N
    obtain ⟨logs,_,rfl⟩ := complete_characterAt hf
    simp only [generalCharacterCatalogue, hf, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    cases h
    apply MulChar.ext
    intro u
    have eval := pairing_eq logs 1 hχ (ZMod.val_coe_unit_coprime u)
    simpa [pairing, coord, LocalLog.one, MulChar.one_apply_coe] using eval

end WeightTwoCusps.Eisenstein.CuspBasis.Search
