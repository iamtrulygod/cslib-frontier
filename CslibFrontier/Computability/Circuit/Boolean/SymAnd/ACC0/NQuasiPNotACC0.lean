/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ENPNotACC0
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.EasyWitnessLemma
public import CslibFrontier.Computability.Complexity.Classes.NQuasiP

/-!
# `NQuasiP ⊄ ACC⁰`

Murray and Williams prove that nondeterministic quasi-polynomial time is not contained in `ACC⁰`
([MurrayWilliams2018], Theorem 1.3, p. 4, in the form `NQP ⊄ ACC⁰`): for every `k`, `d` and
`m ≥ 2` they give a problem in `NTIME[n^(log^e n)]` with no depth-`d`, size-`n^(log^k n)`
`AC⁰[m]` circuits, even with threshold gates at the bottom. This module proves the case of
polynomial-size circuits without threshold gates, with one language for every depth and modulus.

As for `NEXP ⊄ ACC⁰` ([Williams2014], Theorem 1.1;
`Cslib.Circuits.Boolean.SymAnd.not_forall_NTIME_two_pow_mem_ACC0`), the lower bound follows from an
easy-witness lemma ([ImpagliazzoKabanetsWigderson2002]) for the formulas of quasilinear succinct
reductions of problems in `NTIME (2 ^ n)`. By padding, `NQuasiP ⊆ P/poly` already gives
*subexponential* witness circuits for these formulas: of size `c * 2 ^ Nat.nthRoot r n` for every
`r > 0`
(`Cslib.Complexity.EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_PPoly`, a consequence of
[MurrayWilliams2018], Lemma 4.1, by padding). This is weaker than the polynomial-size witnesses of
the `NEXP` argument, yet enough for `exists_hard_formula_deMorgan`: the `AC⁰[m]` circuits for
circuit evaluation turn a circuit of size `c * 2 ^ Nat.nthRoot (2 r_w) n` into one of code length
at most `2 ^ Nat.nthRoot r_w n` at large lengths
(`Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot`).

## Main results

* `Cslib.Circuits.Boolean.SymAnd.not_forall_NQuasiP_mem_ACC0`: `NQuasiP ⊄ ACC⁰`
  ([MurrayWilliams2018], Theorem 1.3; the paper writes `NQP ⊄ ACC⁰`).

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Theorem 1.1]
  [Williams2014]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-- **`NQuasiP ⊄ ACC⁰`** ([MurrayWilliams2018], Theorem 1.3, p. 4, in the form `NQP ⊄ ACC⁰`): some
language in nondeterministic quasi-polynomial time has no polynomial-size circuits of any constant
depth over negation, unbounded fan-in conjunction and disjunction, and `MOD_m` gates, for any
modulus `m ≥ 2`. [MurrayWilliams2018] prove, for every `k`, `d` and `m ≥ 2`, a problem in
`NTIME[n^(log^e n)]` with no depth-`d` `AC⁰[m]` circuits of size `n^(log^k n)`, even with threshold
gates at the bottom; this theorem is the polynomial-size case without threshold gates, with one
language for every depth and modulus. If `NQuasiP ⊆ ACC⁰`, then `P ⊆ ACC⁰` and `NQuasiP ⊆ P/poly`,
and the subexponential easy witnesses
(`EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_PPoly`) for the formulas of the reduction
of `exists_hard_formula_deMorgan` contradict that lemma at a large length. -/
theorem not_forall_NQuasiP_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ ACC0 := by
  intro hall
  obtain ⟨r, H, R, hr, -, hhard⟩ := exists_hard_formula_deMorgan fun L hL =>
    hall L (P_subset_NQuasiP hL)
  obtain ⟨c, hc⟩ := EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_PPoly
    (fun L hL => ACC0_subset_PPoly (hall L hL)) R hr
  obtain ⟨x, hxH, -, hno⟩ := hhard c 0
  obtain ⟨C, hCs, hCsat⟩ := hc x hxH
  have hfalse := hno C hCs
  rw [hCsat] at hfalse
  exact Bool.noConfusion hfalse

end Cslib.Circuits.Boolean.SymAnd
