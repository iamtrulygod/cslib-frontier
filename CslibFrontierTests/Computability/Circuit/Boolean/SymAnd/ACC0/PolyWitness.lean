/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.PolyWitness

/-!
# Tests for the witness language of a succinct reduction

A satisfiable instance of `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`, for the
language of all words and a constant tautological clause, so that the fields of the structure can
hold together, and its witness language is in `E ^ NP`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.PolyWitness

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM

/-- The reduction of the language of all words to the constant tautological 3-CNF
`v ∨ ¬v ∨ v` on one variable. -/
def tautologyReduction : PolySuccinctReduction (Set.univ : Set (List Bool)) where
  addressBits _ := 0
  variableBits _ := 1
  clause _ := [(0, true), (0, false), (0, true)]
  slack := 1
  addressBits_polyTime := ComputableInPolyTime.const 0
  variableBits_polyTime := ComputableInPolyTime.const 1
  clause_polyTime := ComputableInPolyTime.const _
  length_clause _ _ := rfl
  clause_lt _ _ l hl := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide
  addressBits_le _ := Nat.zero_le _
  variableBits_le x := by omega
  mem_iff _ := iff_of_true (Set.mem_univ _) ⟨fun _ => true, by decide⟩

/-- The witness language of the tautological reduction is in `E ^ NP`. -/
example : (tautologyReduction.witnessLanguage : Set (List Bool)) ∈ ENP encBits :=
  tautologyReduction.witnessLanguage_mem_ENP

/-- Its formula is satisfiable. -/
example (x : List Bool) : tautologyReduction.formula x ∈ SAT :=
  tautologyReduction.formula_mem_SAT (Set.mem_univ x)

end CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.PolyWitness
