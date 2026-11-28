/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredReduction

/-!
# Tests for the anchored language and the reduction from `TQBF`

Concrete checks for `Cslib.Complexity.QBFProtocol.anchoredLanguage`, the padding functions and
the reduction `tqbfToAnchored`:

* `padUnary`, `padTo`, `stripWord` and `bitAt` on small inputs, including the case where padding
  does not truncate;
* `firstLen` finds the end of the first formula in a token list followed by a second formula;
* membership of concrete words in `anchoredLanguage`: all-`true` words, a bare `false`;
* `tqbfToAnchored` sends the true formula `⊤` into the language and the false formula `⊥` out;
* validity of anchored instances is decided by `validB`: a wrong block length is rejected;
* `encAnchoredUnary` is the encoding of the tuple of fields.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage

open Cslib.Complexity Cslib.Complexity.QBFProtocol Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Padding and decoding of words -/

example : padUnary 4 2 = [true, true, false, false] := by decide

/-- A number above the width is not truncated: all of its `true`s are kept. -/
example : padUnary 2 3 = [true, true, true] ∧ (padUnary 2 3).length = 3 := by decide

example : padTo 4 [false, true] = [true, true, false, true] := by decide

/-- `padTo` does not truncate a word longer than the target. -/
example : padTo 1 [false, true, true] = [false, true, true] := by decide

example : stripWord [true, true, false, true] = [false, true] := by decide

example : stripWord [true, true] = [] := by decide

/-- Stripping undoes padding. -/
example : stripWord (padTo 5 [false, true]) = [false, true] := by decide

example : bitAt 6 1 = true ∧ bitAt 6 0 = false ∧ bitAt 6 2 = true ∧ bitAt 6 3 = false := by
  decide

/-! ### The end of the first formula -/

/-- The first formula `x₀ ∧ ⊤` has three tokens; the following `⊤` is not counted. -/
example : firstLen ((ArithQBF.bin .and (.var 0) .top).tokens ++ [(.top, 0)]) = 3 := by
  decide

example : firstLen [] = 0 := by decide

/-! ### Membership in the anchored language -/

example : [true, true] ∈ anchoredLanguage := Or.inl (by decide)

/-- A bare `false` is not the word of an anchored instance: the empty word is not. -/
example : [false] ∉ anchoredLanguage := by
  rintro (h | ⟨u, hu, h⟩)
  · simp [stripWord] at h
  · have : u = [] := by simpa [stripWord] using h.symm
    subst this
    obtain ⟨I, hI, hw, -⟩ := hu
    have := length_encAnchored hI
    rw [hw] at this
    simp [anchoredLength] at this
    omega

/-! ### The reduction from `TQBF` -/

/-- The true formula `⊤` is sent into the anchored language. -/
example : tqbfToAnchored .top ∈ anchoredLanguage :=
  (mem_TQBF_iff_tqbfToAnchored _).1 top_mem_TQBF

/-- The false formula `⊥` is sent outside the anchored language. -/
example : tqbfToAnchored .bot ∉ anchoredLanguage :=
  fun h => bot_notMem_TQBF ((mem_TQBF_iff_tqbfToAnchored _).2 h)

/-- A formula with a free variable is sent to the fixed word `[false]`. -/
example : tqbfToAnchored (.var 0) = [false] := by
  simp [tqbfToAnchored, Cslib.Logic.PL.QBF.Closed]

/-! ### Validity of anchored instances -/

/-- The block of a wrong length is not valid: the first formula of `⊤`'s tokens has one token,
not five. -/
example : ¬ (AnchoredInstance.mk .top 0 5 [0] 0).Valid := fun h => by
  have e : (loopInput QBF.top).tokens = [(.top, 0)] := by
    decide
  have := h.firstLen_eq
  simp only [List.drop_zero, e] at this
  revert this
  decide

/-- The block of the right length passes the Boolean validity check. -/
example : validB (AnchoredInstance.mk .top 0 1 [0] 0) = true := by decide

/-! ### The encoding of anchored instances -/

/-- `encAnchoredUnary` is the pairing of the encodings of the fields, unpadded. -/
example (I : AnchoredInstance) :
    encAnchoredUnary I = encPair encQBF (encPair encUnary (encPair encUnary
      (encPair (encList encUnary) encUnary))) (I.formula, I.start, I.len, I.point, I.bit) :=
  rfl

end CslibFrontierTests.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage
