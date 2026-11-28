/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Logics.Propositional.CNF.Encoding
public import CslibFrontier.Computability.Complexity.Problems.SAT

/-!
# Succinct 3-CNF reductions with a polynomial-time clause function

A succinct reduction of a problem `H` to 3-SAT describes, for each input `x`, a formula with
`2 ^ addressBits x` clauses of three literals over the variables below `2 ^ variableBits x`, by a
clause function computed in polynomial time from `x` and a clause index
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`). The reduction of
[Williams2014], Fact 3.1, has this form with `addressBits x` and `variableBits x` at most
`|x| + 5 log (|x| + 2) + c`; it is constructed in
`CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction`.

Fact 3.1 says that for every problem `L` in nondeterministic time `O(2 ^ n)` there is a constant
`c` such that every `x` of length `n` has a formula with `2 ^ a` clauses over `2 ^ r` variables,
`a, r ≤ n + c log n + c`, given by a circuit `C_x` of size `c n ^ c + c` that computes the `i`-th
clause from `i`. The structure differs from it in these ways. The clause function is a
polynomial-time function of `(x, i)` rather than a circuit `C_x`, and its running time is a
polynomial that may depend on `H`, not `c n ^ c + c` with the same `c`. The coefficient of
`log` is the fixed number `5`, as the order of the quantifiers requires (`c` is chosen before the
problem in the statement of Fact 3.1, whereas here only the additive `slack` depends on `H`).

## Main definitions

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction`: a succinct 3-CNF reduction with
  a polynomial-time clause function.
* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.formula`: its formula for an
  input.

## Main results

* `Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.formula_mem_SAT`: the formula of
  an instance in `H` is satisfiable.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*][Williams2014], Fact 3.1.
-/

public section

namespace Cslib.Complexity.CookLevin.Quasilinear

open Turing Turing.MultiTapeTM Cslib.Logic.PL

/-- A succinct 3-CNF reduction of `H` whose clause function runs in polynomial time: on `x`, the
formula has `2 ^ addressBits x` clauses, clause `i` is `clause (x, i)`, with three literals over the
variables below `2 ^ variableBits x`, and both numbers of bits are at most
`|x| + 5 log (|x| + 2) + slack`, where only the additive `slack` depends on `H`. -/
structure PolySuccinctReduction (H : Set (List Bool)) where
  /-- the number of bits of a clause index -/
  addressBits : List Bool → ℕ
  /-- the number of bits of a variable -/
  variableBits : List Bool → ℕ
  /-- the clause function -/
  clause : List Bool × ℕ → Clause ℕ
  /-- the additive slack of the numbers of bits -/
  slack : ℕ
  addressBits_polyTime : ComputableInPolyTime addressBits encBits encUnary
  variableBits_polyTime : ComputableInPolyTime variableBits encBits encUnary
  clause_polyTime : ComputableInPolyTime clause (encPair encBits encNat) (encClause encNat)
  length_clause : ∀ x i, (clause (x, i)).length = 3
  clause_lt : ∀ x i, ∀ l ∈ clause (x, i), l.1 < 2 ^ variableBits x
  addressBits_le : ∀ x, addressBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + slack
  variableBits_le : ∀ x, variableBits x ≤ x.length + 5 * Nat.log 2 (x.length + 2) + slack
  mem_iff : ∀ x, x ∈ H ↔
    CNF.Satisfiable ((List.range (2 ^ addressBits x)).map fun i => clause (x, i))

end Cslib.Complexity.CookLevin.Quasilinear

namespace Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction

open Cslib.Logic.PL

variable {H : Set (List Bool)} (R : PolySuccinctReduction H)

/-- The formula of an instance: its `2 ^ addressBits x` clauses. -/
@[expose] def formula (x : List Bool) : CNF ℕ :=
  (List.range (2 ^ R.addressBits x)).map fun i => R.clause (x, i)

/-- The number of bits of a clause index is at most `|x| + c log (|x| + 2) + c` for the single
constant `c = 5 + slack`. -/
theorem addressBits_le_mul (x : List Bool) :
    R.addressBits x ≤
      x.length + (5 + R.slack) * Nat.log 2 (x.length + 2) + (5 + R.slack) := by
  have := R.addressBits_le x
  have h : 5 * Nat.log 2 (x.length + 2) ≤ (5 + R.slack) * Nat.log 2 (x.length + 2) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- The formula of an instance in `H` is satisfiable. -/
theorem formula_mem_SAT {x : List Bool} (hx : x ∈ H) : R.formula x ∈ SAT :=
  (R.mem_iff x).1 hx

end Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction
