/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardTable

/-!
# Tests for hard instances of unbounded length

`Cslib.Complexity.EasyWitness.exists_large_hard` with the witness notion "a witness of size `s`
exists when `|x| ≤ s`" (`E x s := x.length ≤ s`) and the constant size bound `s c x = c`: every
hypothesis holds, and the conclusion gives, for any `c` and `N₀`, an instance of length at least
`N₀` that has no witness of size `c`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.HardTable

open Cslib.Complexity.EasyWitness

/-- **Nonvacuity of `exists_large_hard`**: all hypotheses hold for `E x s := |x| ≤ s`, `s c x = c`
and `H` the words, and the conclusion yields a word of length at least `10` with no witness of
size `3`. -/
example : ∃ x ∈ (Set.univ : Set (List Bool)), 10 ≤ x.length ∧ ¬ x.length ≤ 3 := by
  refine exists_large_hard (E := fun x s => x.length ≤ s) (s := fun c _ => c)
    (fun x _ => ⟨x.length, le_rfl⟩) (fun _ s s' hss' h => h.trans hss') (fun _ _ => le_rfl)
    (fun _ _ _ hcc' => hcc') (fun c => ?_) 3 10
  exact ⟨List.replicate (c + 1) true, trivial, by simp⟩

end CslibFrontierTests.Computability.Complexity.Classes.EasyWitness.HardTable
