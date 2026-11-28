/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Derandomizer
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Growth
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.HardDiagonal
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ProtocolParams
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.QPMA
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Structured
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.StructuredInstance

/-!
# Tests for the quasi-polynomial protocol and its parameters

Concrete checks for the Merlin–Arthur protocols with advice of Murray and Williams,
Theorem 3.1:

* two trivial `QPMA`s, one whose Arthur always accepts and one whose Arthur always rejects, have
  the language of all words and the empty language, tested through `QPMA.mem_language_iff`, and
  soundness (`QPMA.card_le_of_notMem_language`) applies to the rejecting protocol;
* `Structured` is not trivially satisfiable: it fails for the language of all words, whose
  `PSPACE`-hardness would make the empty language, which is in `PSPACE`, reduce to a language
  containing every word; it holds for the anchored language, which differs from the language of
  all words on the word `[false]`;
* the padding length `padLen`, the protocol parameters `instBound`, `advBound`, `proofLen`,
  `coinLen` and `gateBound` at small lengths;
* `QuasiPolyBound` on small numbers: true and false instances, and the closure under products;
* the words `Derandomizer.word` of an instance, advice and a derandomizer instance: the
  extractors `unframe`, `adviceOf`, `instOf` and the guard `lengthOk` on concrete words.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Protocol

open Cslib Cslib.Complexity Cslib.Complexity.EasyWitness.QuasiPoly Cslib.Complexity.QBFProtocol
  Cslib.Complexity.EasyWitness.QuasiPoly.Protocol Turing.MultiTapeTM

/-! ### Trivial protocols -/

/-- The protocol with no advice, proof or coins, whose Arthur answers `b`. -/
def trivial (b : Bool) : QPMA where
  advice _ := []
  proofLen _ := 0
  coinLen _ := 0
  arthur _ := b
  k := 0
  arthur_polyTime := ComputableInPolyTime.const b
  proofLen_polyTime := ComputableInPolyTime.const 0
  coinLen_polyTime := ComputableInPolyTime.const 0
  advice_le n := by simp
  len_le n := by simp
  promise x hx π := by
    cases b
    · simp
    · exact absurd ⟨π, fun _ => rfl⟩ hx

/-- An accepting Arthur gives the empty proof, accepted on the empty coin string. -/
example : [true, false] ∈ (trivial true).language :=
  ((trivial true).mem_language_iff _).2 ⟨fun i => i.elim0, fun _ => rfl⟩

/-- A rejecting Arthur gives the empty language: no proof is accepted. -/
example : [true, false] ∉ (trivial false).language := by
  rw [QPMA.mem_language_iff]
  rintro ⟨π, h⟩
  exact Bool.false_ne_true (h fun i => i.elim0)

/-- The language of the accepting protocol is everything, that of the rejecting one is empty. -/
example : (∀ x, x ∈ (trivial true).language) ∧ ∀ x, x ∉ (trivial false).language := by
  constructor
  · exact fun x => ((trivial true).mem_language_iff _).2 ⟨fun i => i.elim0, fun _ => rfl⟩
  · intro x hx
    obtain ⟨π, h⟩ := (QPMA.mem_language_iff _ _).1 hx
    exact Bool.false_ne_true (h fun i => i.elim0)

/-- Soundness for the rejecting protocol: the one proof is accepted on no coin string. -/
example (π : BitString ((trivial false).proofLen 2)) :
    3 * (Finset.univ.filter fun ρ : BitString ((trivial false).coinLen 2) =>
      (trivial false).arthur ([true, false], (trivial false).advice 2, List.ofFn π,
        List.ofFn ρ) = true).card ≤ 2 ^ (trivial false).coinLen 2 :=
  (trivial false).card_le_of_notMem_language (x := [true, false]) (by
    rw [QPMA.mem_language_iff]
    rintro ⟨π', h⟩
    exact Bool.false_ne_true (h fun i => i.elim0)) π

/-! ### Structured languages -/

/-- **`Structured` is not trivial**: the language of all words is not structured, because the
empty language is in `PSPACE` and would reduce to it, mapping the empty word out of the empty
language into the language of all words. -/
example : ¬ Structured (Set.univ : Language Bool) := fun h => by
  obtain ⟨f, -, hf⟩ := h.hard encBits (∅ : Set (List Bool)) (P_subset_PSPACE empty_mem_P)
  exact (hf []).2 (Set.mem_univ _)

/-- The anchored language is structured, and is not the language of all words: `[false]` is not
in it (a bare `false` is not followed by a valid instance). -/
example : Structured anchoredLanguage ∧ [true] ∈ anchoredLanguage ∧
    [false] ∉ anchoredLanguage := by
  refine ⟨⟨nil_mem_anchoredLanguage, cons_true_mem_anchoredLanguage, exists_dsr_anchoredLanguage,
    exists_check_anchoredLanguage, anchoredLanguage_pspaceHard⟩, ?_, ?_⟩
  · exact (cons_true_mem_anchoredLanguage []).2 nil_mem_anchoredLanguage
  · rw [cons_false_mem_anchoredLanguage]
    rintro ⟨I, hI, hw, -⟩
    have := length_encAnchored hI
    rw [hw] at this
    simp [anchoredLength] at this
    omega

/-! ### Parameters -/

example : padLen 0 = 2 := by decide

example : padLen 2 = 16 := by decide

/-- The padding exceeds the instance length: `n < padLen n`, on the concrete length `5`. -/
example : 5 < padLen 5 := lt_padLen 5

/-- The instance bound `2 ^ ((c + 1) (⌊log₂ n⌋ + 1) ^ 2)`: `2 ^ 4` at `c = 0`, `n = 2`. -/
example : instBound 0 2 = 16 := by decide

/-- Lengths below `2` have no advice bound beyond the length, no proof and no coins. -/
example : advBound 3 1 = 1 ∧ proofLen 3 1 = 0 ∧ coinLen 3 5 1 = 0 := by decide

/-- At length `2` the advice bound is the instance bound, and the proof and the coins have the
exponents `2 ((c + 2) ^ 2 (⌊log₂ n⌋ + 1) ^ 4) + 12 = 140` and
`d ((c + 1) (⌊log₂ n⌋ + 1) ^ 2 + 2) = 6` at `c = 0`, `d = 1`. -/
example : advBound 0 2 = 16 ∧ proofLen 0 2 = 2 ^ 140 ∧ coinLen 0 1 2 = 2 ^ 6 := by decide

/-- The gate bound is the padding of the advice bound plus two: `padLen 16 + 2 = 2 ^ 25 + 2`. -/
example : gateBound 0 2 = 2 ^ 25 + 2 := by decide

/-! ### Quasi-polynomial bounds -/

/-- `3 ≤ 2 ^ 2 ^ 1` but `5 ≰ 2 ^ 2 ^ 1`. -/
example : QuasiPolyBound 2 3 1 := by unfold QuasiPolyBound; decide

example : ¬ QuasiPolyBound 2 5 1 := by unfold QuasiPolyBound; decide

/-- The product of two numbers bounded at degree `1` is bounded at degree `2`. -/
example : QuasiPolyBound 2 (3 * 3) (max 1 1 + 1) :=
  QuasiPolyBound.mul le_rfl (by unfold QuasiPolyBound; decide)
    (by unfold QuasiPolyBound; decide)

/-- The degree is needed: `9` is not bounded at degree `1`. -/
example : ¬ QuasiPolyBound 2 9 1 := by unfold QuasiPolyBound; decide

/-! ### The words of the derandomizer -/

open Derandomizer

/-- The words of an instance, its advice and its instance are separated by frames. -/
example : unframe (word [true] [false, true] [true, true]) = [true] := by decide

example : adviceOf (word [true] [false, true] [true, true]) = [false, true] := by decide

example : instOf (word [true] [false, true] [true, true]) = [true, true] := by decide

/-- `lengthOk` is `|x| + 2 ≤ |z|`: true for `|x| = 1`, `|z| = 3`, false for `|z| = 2`. -/
example : lengthOk (word [true] [] [true, true, true]) = true ∧
    lengthOk (word [true] [] [true, true]) = false := by decide

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Protocol
