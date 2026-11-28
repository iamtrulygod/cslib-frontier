/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Complexity.Classes.NP
import CslibFrontier.Computability.Complexity.Reduction
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tests for the quasilinear succinct reduction

A module client of
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction` and `.Succinct`: the
empty language is in nondeterministic time `2 ^ n`, so `exists_polySuccinctReduction` gives a
succinct reduction `R` of it; the formula of `R` is unsatisfiable at every input, it has
`2 ^ addressBits x` clauses of three literals, and the numbers of bits obey the uniform bounds.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Reduction

open Cslib Cslib.Complexity Cslib.Complexity.CookLevin.Quasilinear Cslib.Logic.PL
  Turing.MultiTapeTM Filter

/-- The empty language is in nondeterministic time `2 ^ n`. -/
theorem empty_mem_NTIME : (∅ : Set (List Bool)) ∈ NTIME encBits (fun n => 2 ^ n) := by
  obtain ⟨k, hk⟩ := mem_NP_iff_exists_mem_NTIME.1 (P_subset_NP empty_mem_P)
  refine NTIME_mono_of_eventually_le ?_ hk
  have hlo := isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k (one_lt_two : (1 : ℝ) < 2)
  filter_upwards [hlo.bound (zero_lt_one' ℝ)] with n hn
  have h : (n : ℝ) ^ k ≤ 2 ^ n := by
    simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n ^ k),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n)] using hn
  exact_mod_cast h

/-- A succinct reduction of the empty language exists. -/
example : Nonempty (PolySuccinctReduction (∅ : Set (List Bool))) :=
  exists_polySuccinctReduction empty_mem_NTIME

/-- Its formula is unsatisfiable at every input, since the language is empty. -/
example (R : PolySuccinctReduction (∅ : Set (List Bool))) (x : List Bool) :
    R.formula x ∉ SAT := fun h => (R.mem_iff x).2 h

/-- Every clause of the formula has three literals. -/
example (R : PolySuccinctReduction (∅ : Set (List Bool))) (x : List Bool) :
    ∀ c ∈ R.formula x, c.length = 3 := by
  intro c hc
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hc
  exact R.length_clause x i

/-- The numbers of bits are at most `|x| + 5 log (|x| + 2) + slack`, with a constant that
depends on the language only. -/
example (R : PolySuccinctReduction (∅ : Set (List Bool))) (x : List Bool) :
    R.addressBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + R.slack ∧
      R.variableBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + R.slack :=
  ⟨R.addressBits_le x, R.variableBits_le x⟩

end CslibFrontierTests.Computability.Complexity.CookLevin.Quasilinear.Reduction
