/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ProtocolSemantics
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Structured
public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredChecker

/-!
# A structured `PSPACE`-hard language

The anchored language `Cslib.Complexity.QBFProtocol.anchoredLanguage`, the bits of the values of
the subformulas of the arithmetization of a quantified Boolean formula ([Shamir1992],
[Shen1992]), is structured (`Cslib.Complexity.EasyWitness.QuasiPoly.Structured`): it has the
properties of the language of [MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses, as in
[Santhanam2009] and [TrevisanVadhan2007], in circuit form and without membership in `PSPACE`. It
contains the empty word and is closed under prepending `true`
(`Cslib.Complexity.QBFProtocol.nil_mem_anchoredLanguage`,
`Cslib.Complexity.QBFProtocol.cons_true_mem_anchoredLanguage`), it is downward self-reducible from
circuits (`Cslib.Complexity.QBFProtocol.exists_dsr_anchoredLanguage`) and `PSPACE`-hard
(`Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard`). This file proves the checker: the
checker `Cslib.Complexity.QBFProtocol.chk` runs the machine verifier on the claim of the value of
an instance against the prover that answers by values read from the circuit, accepting on every
coin string when the circuit is correct and on at most a third of them against every word in place
of the circuit when the instance is not in the language. The coins of the machine are the first of
the coins of the checker, and the count of a prefix of the coins extends to all of them.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_check_anchoredLanguage`: the checker.
* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_structured`: a structured language exists.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.2
* [R. Santhanam, *Circuit lower bounds for Merlin–Arthur classes*][Santhanam2009]
* [L. Trevisan, S. Vadhan, *Pseudorandomness and average-case complexity via uniform
  reductions*][TrevisanVadhan2007]
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

open Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Finset
  Cslib.Complexity.QBFProtocol

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **The checker of the anchored language**: the clause `check` of
`Cslib.Complexity.EasyWitness.QuasiPoly.Structured` for the anchored language. -/
theorem exists_check_anchoredLanguage :
    ∃ (q : Polynomial ℕ) (chk : List Bool × List Bool × List Bool → Bool),
      ComputableInPolyTime chk (encPair encBits (encPair encBits encBits)) encBool ∧
      (∀ (y : List Bool) (C : Circuit signature y.length 1),
        C.Computes interpretation (single (anchoredLanguage.slice y.length)) →
        y ∈ anchoredLanguage →
        ∀ ρ : BitString (q.eval y.length), chk (y, evalPrefix C, List.ofFn ρ) = true) ∧
      (∀ y, y ∉ anchoredLanguage → ∀ w : List Bool,
        3 * #{ρ : BitString (q.eval y.length) | chk (y, w, List.ofFn ρ) = true} ≤
          2 ^ q.eval y.length) := by
  obtain ⟨_, k, Control, hfin, M, cc, d, hreal⟩ := isOraclePPTOn_claimVerifier
  have := hfin
  have hM : Realizes M cc d := fun J S oracle s => hreal J S oracle s
  obtain ⟨q, hq⟩ := exists_coin_bound cc d
  refine ⟨q, chk M cc d, computableInPolyTime_chk M cc d, ?_, ?_⟩
  · intro y C hC hy ρ
    obtain ⟨t, hok, hall⟩ := chk_complete M cc d hM hy hC
    exact hall _ (by rw [List.length_ofFn]; exact hq y _ t hok)
  · intro y hy w
    obtain ⟨t, P, hok, hchk, hcard⟩ := chk_sound M cc d hM hy w
    have htN : t ≤ q.eval y.length := hq y w t hok
    have hfilter : #{ρ : BitString (q.eval y.length) | chk M cc d (y, w, List.ofFn ρ) = true} =
        #{ρ : BitString (q.eval y.length) | P ((List.ofFn ρ).take t) = true} := by
      refine congrArg Finset.card (Finset.filter_congr fun ρ _ => ?_)
      rw [hchk _ (by rw [List.length_ofFn]; exact htN)]
    rw [hfilter, Cslib.BitString.card_filter_take htN (fun l => P l = true)]
    calc 3 * (2 ^ (q.eval y.length - t) * #{ρ : BitString t | P (List.ofFn ρ) = true})
        = 2 ^ (q.eval y.length - t) * (3 * #{ρ : BitString t | P (List.ofFn ρ) = true}) := by
          ring
      _ ≤ 2 ^ (q.eval y.length - t) * 2 ^ t := Nat.mul_le_mul_left _ hcard
      _ = 2 ^ q.eval y.length := by rw [← pow_add, Nat.sub_add_cancel htN]

/-- **A structured language exists**: the anchored language of the values of the subformulas of
the arithmetization of a quantified Boolean formula has the properties of the language of
[MurrayWilliams2018], Theorem 2.2, that their Theorem 3.1 uses (`Structured`: circuit forms of the
downward self-reduction and of the checker, over De Morgan circuits
`Cslib.Circuits.Boolean.signature`, and `PSPACE`-hardness without membership in `PSPACE`). -/
theorem exists_structured : ∃ K : Language Bool, Structured K :=
  ⟨anchoredLanguage, nil_mem_anchoredLanguage, cons_true_mem_anchoredLanguage,
    exists_dsr_anchoredLanguage, exists_check_anchoredLanguage, anchoredLanguage_pspaceHard⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
