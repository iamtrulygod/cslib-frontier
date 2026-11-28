/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.Compression
import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0

/-!
# Tests for the compression words and clause bits

* `unaryWord` and `queryBit` on a concrete `queryWord` (with `queryBit_queryWord`);
* `clauseOutputBits` on a three-literal clause;
* boundary witness: with width `r = 1` the variables `2` and `3` do not fit, `clauseOutputBits`
  produces blocks of the wrong length, and two distinct clauses give the same bits. This is why
  the variable numbers must be below `2 ^ r`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.Compression

open Cslib Cslib.Circuits.Boolean Cslib.Circuits.Boolean.SymAnd
  Cslib.Circuits.Boolean.SymAnd.Compression

example : Compression.unaryWord 3 1 = [true, false, false] := by decide

example : Compression.unaryWord 3 3 = [true, true, true] ∧
    Compression.unaryWord 3 0 = [false, false, false] := by decide

/-- The function whose bit is queried: the concatenation of the input and the query bits. -/
def F : List Bool × List Bool → List Bool := fun p => p.1 ++ p.2

/-- Output bit `1` of `F ([true], [false]) = [true, false]` is read back from the query word. -/
example : queryBit (fun _ => 2) F (queryWord 2 [true] 1 [false]) = false := by
  rw [queryBit_queryWord (J := fun _ => 2) (by decide)]
  decide

/-- Output bit `0` of the same function is `true`. -/
example : queryBit (fun _ => 2) F (queryWord 2 [true] 0 [false]) = true := by
  rw [queryBit_queryWord (J := fun _ => 2) (by decide)]
  decide

example : clauseOutputBits 2 [(1, true), (2, false), (3, true)] =
    [false, true, true, true, false, false, true, true, true] := by decide

/-- Boundary witness: the width-one block of variable `2` has three bits instead of two. -/
example : (clauseOutputBits 1 [(2, true)]).length = 3 := by decide

/-- Boundary witness: two distinct clauses collide at width `1` when a variable is `≥ 2`. -/
example : clauseOutputBits 1 [(1, false), (2, true)] = clauseOutputBits 1 [(2, true), (0, true)] ∧
    ([(1, false), (2, true)] : Cslib.Logic.PL.Clause ℕ) ≠ [(2, true), (0, true)] := by decide

end CslibFrontierTests.Computability.Circuit.Boolean.SymAnd.ACC0.Compression
