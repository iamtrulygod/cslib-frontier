/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Structure

/-!
# Tests for the bounds on the variables and the sizes of the families

Exhaustive checks, by `decide`, on the layout of one work tape, a state code of width `2` and
input length `1`, of the statements of
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Bounds` and `.Structure`: every
variable of the constants, the records, the arrays and the flags is below the first fresh variable
`AUX`, the number of constraints of each family is at most `MAXI`, and the finite part fits in a
record.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Bounds

open Cslib.Complexity.CookLevin.Quasilinear

/-- The layout of one work tape, a state code of width `2`, input length `1` and slack `0`. -/
def Λ : Layout := ⟨1, 2, 1, 0⟩

/-- Every bit of every record is numbered below `AUX`. -/
example : (List.range Λ.N).all (fun t => (List.range Λ.RB).all fun f =>
    decide (Λ.vRec t f < Λ.AUX)) = true := by decide

/-- Every flag of the network is numbered below `AUX`. -/
example : (List.range Λ.k).all (fun j => (List.range Λ.L).all fun ℓ =>
    (List.range Λ.N).all fun w => decide (Λ.vFlag j ℓ w < Λ.AUX)) = true := by decide

/-- Every bit of every array after `0, …, L` layers is numbered below `AUX`. -/
example : (List.range Λ.k).all (fun j => (List.range (Λ.L + 1)).all fun ℓ =>
    (List.range Λ.N).all fun w => (List.range Λ.P).all fun b =>
      decide (Λ.arrAt j ℓ w b < Λ.AUX)) = true := by decide

/-- The number of constraints of every family is at most `MAXI`. -/
example : Family.all.all (fun fam => decide (Λ.count fam ≤ Λ.MAXI)) = true := by decide

/-- The finite part fits in a record. -/
example : Λ.C ≤ Λ.RB := by decide

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Bounds
