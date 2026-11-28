/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.FormulaVerifier
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Protocol
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.StructuredInstance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# The easy-witness lemma for `NQuasiP`

The easy-witness lemma of Murray and Williams for `NQuasiP` ([MurrayWilliams2018], Lemma 1.3, from
their Lemma 4.1), under `NQuasiP ⊆ P/poly`: there is an exponent `K` such that every verifier `V`
of a language in `NQuasiP` (`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`) has easy witnesses:
every `x` with a witness has one that is the truth table of a function with
`2 ^ (c (log₂ |x| + 1) ^ K)` gates
(`Cslib.Complexity.EasyWitness.QuasiPoly.easyWitness_of_NQuasiP_subset_PPoly`).

The proof needs a language with the properties of [MurrayWilliams2018], Theorem 2.2, that their
Theorem 3.1 uses (`Cslib.Complexity.EasyWitness.QuasiPoly.Structured`); the anchored language of
`Cslib.Complexity.QBFProtocol.anchoredLanguage` has them
(`Cslib.Complexity.EasyWitness.QuasiPoly.exists_structured`). Suppose that some verifier has no
easy witnesses.

* The Merlin–Arthur protocol of [MurrayWilliams2018], Theorem 3.1, built from that language, has
  a language that at every large length `n` needs more than `C (n + 1) ^ e` gates at `n` or more
  than `C (s₂ n + 1) ^ e` gates at `s₂ n`
  (`Cslib.Complexity.EasyWitness.QuasiPoly.exists_QPMA_almost_everywhere_hard`).
* The instances without easy witnesses derandomize that protocol in `NQuasiP`, so that both slices
  have circuits of size `C (n + 1) ^ e` for unboundedly many `n`
  (`Cslib.Complexity.EasyWitness.QuasiPoly.exists_frequently_small_pair_of_hardWitnesses`).

The two conclusions contradict each other at a large `n`. The exponent `K` is fixed by the
protocol, so it does not depend on the verifier.

For the formulas of a polynomial-time succinct 3-CNF reduction `R` of a problem `H`, the lemma
applied to the verifier of the satisfying truth tables of the formula of `x`
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on the instances
`x` padded to length `2 ^ (|x| ^ (1 / ρ) + 1)`, gives witness circuits of size
`c 2 ^ Nat.nthRoot r |x|` for every `r > 0`
(`Cslib.Complexity.EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_PPoly`), the form that
the proof of `NQuasiP ⊄ ACC⁰` uses.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.easyWitness_of_NQuasiP_subset_PPoly`: the easy-witness
  lemma for `NQuasiP`.
* `Cslib.Complexity.EasyWitness.QuasiPoly.subexpWitness_of_NQuasiP_subset_PPoly`: subexponential
  witness circuits for succinct formulas.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

open Circuits Circuits.Boolean Filter

/-- **The easy-witness lemma for `NQuasiP`** ([MurrayWilliams2018], Lemma 1.3, from their
Lemma 4.1), under `NQuasiP ⊆ P/poly`. There is an exponent `K` such that for every verifier `V` of
a language in `NQuasiP` (`QuasiPolyVerifier`: `V` runs within time `T` with
`T (x, y) ≤ C 2 ^ (log₂ |x| + 1) ^ k` on the witnesses `y` of length `ℓ x`, where `ℓ` is
computable in polynomial time into binary and `ℓ x < 2 ^ (log₂ |x| + 1) ^ B`), there is a `c` such
that every `x` with a witness `y` that `V` accepts has an accepted witness made of the first `ℓ x`
bits of the truth table of a Boolean function on `⌈log₂ (ℓ x)⌉` inputs with at most
`2 ^ (c (log₂ |x| + 1) ^ K)` gates.

[MurrayWilliams2018], Lemma 4.1, says that there are `e, g ≥ 1` such that, for every increasing
time-constructible `s`, `s₂(n) = s(e n) ^ e` and `t`, if `NTIME[O(t(n) ^ e)] ⊆ SIZE[s(n)]` then
every language in `NTIME[t(n)]` has witness circuits of size `s₂(s₂(s₂(n))) ^ (2 g)`, provided
that (a) `s(n) < 2 ^ (n / e) / n` and (b) `t(n) ≥ s₂(s₂(s₂(n))) ^ d` for a sufficiently large
constant `d`. At `s(n) = 2 ^ (log n) ^ k` this is Lemma 1.3: there is a `c ≥ 1` such that, for all
`k ≥ 1`, if `NQP ⊆ SIZE[2 ^ (log n) ^ k]` then every language in `NQP` has witness circuits of size
`2 ^ (c (log n) ^ (k ^ 3))`. This theorem differs as follows.

* The hypothesis is `NQuasiP ⊆ P/poly`, which implies the hypothesis of Lemma 1.3 for every
  `k > 1`; the conclusion is that of Lemma 1.3 with an unspecified `K` in place of `k ^ 3`.
* The exponent `K` is an unspecified constant fixed by the Merlin–Arthur protocol of
  [MurrayWilliams2018], Theorem 3.1, built here with quasi-polynomial proofs and coins. It does
  not depend on `V`; the constant `c` does, while in [MurrayWilliams2018] it is universal.
* A verifier is a function `V` of the instance and a witness of length exactly `ℓ x`, computable
  on multi-tape machines within the time bound `T`; its language is in `NQuasiP`
  (`Cslib.Complexity.EasyWitness.QuasiPolyVerifier.language_mem_NQuasiP`).
* Circuits are De Morgan circuits (`Cslib.Circuits.Boolean.signature`), measured by their number
  of gates. A witness circuit is a Boolean function whose truth table, in the order of
  `MCSP.truthTable` (input `j` is bit `j` of the position, least significant first) and cut to
  `ℓ x` bits, is an accepted witness. [MurrayWilliams2018] instead completes the witness by
  `1 0 ⋯ 0` to a power of two and reads the inputs in lexicographic order. -/
theorem easyWitness_of_NQuasiP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ PPoly) :
    ∃ K : ℕ, ∀ V : QuasiPolyVerifier, ∃ c : ℕ, ∀ x y : List Bool,
      y.length = V.witnessLen x → V.verify (x, y) = true →
        ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
          complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) ∧
          V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  obtain ⟨M, s₂, k, hs₂, hhard⟩ := exists_QPMA_almost_everywhere_hard exists_structured.choose_spec
  obtain ⟨K, hK⟩ := exists_frequently_small_pair_of_hardWitnesses hN M hs₂
  refine ⟨K, fun V => ?_⟩
  by_contra hcon
  have hfail : ∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) →
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true := by
    intro c
    by_contra hc
    refine hcon ⟨c, fun x y hy hVy => ?_⟩
    by_contra hxf
    exact hc ⟨x, y, hy, hVy, fun f hf hfV => hxf ⟨f, hf, hfV⟩⟩
  obtain ⟨C, e, hsmall⟩ := hK V hfail
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (hhard C e)
  obtain ⟨n, hn, h₁, h₂⟩ := hsmall N₀
  rcases hN₀ n hn with h | h <;> omega

/-! ### Succinct formulas -/

section padding

variable {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H)

/-- The words `frame x ++ z` with `|x| < (log₂ |z|) ^ ρ`. -/
private def padOk (ρ : ℕ) (w : List Bool) : Bool :=
  decide ((unframe w).length < Nat.log 2 (dropFrame w).length ^ ρ)

private theorem computableInPolyTime_padOk (ρ : ℕ) :
    ComputableInPolyTime (padOk ρ) encBits encBool :=
  ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe)
    ((ComputableInPolyTime.unary_pow ρ).comp (ComputableInPolyTime.unary_log_two.comp
      (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame)))

/-- On a padded word, `log₂ |w| + 1 ≥ 2` and `|x| + 1 ≤ (log₂ |w| + 1) ^ ρ`. -/
private theorem padOk_bounds {ρ : ℕ} (hρ : 0 < ρ) {w : List Bool} (h : padOk ρ w = true) :
    2 ≤ Nat.log 2 w.length + 1 ∧ (unframe w).length + 1 ≤ (Nat.log 2 w.length + 1) ^ ρ := by
  have h1 := of_decide_eq_true h
  have hlog : Nat.log 2 (dropFrame w).length ≤ Nat.log 2 w.length :=
    Nat.log_mono_right (length_dropFrame_le w)
  have hpos : 1 ≤ Nat.log 2 (dropFrame w).length := by
    by_contra h0
    rw [show Nat.log 2 (dropFrame w).length = 0 by omega, zero_pow hρ.ne'] at h1
    omega
  exact ⟨by omega, Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_left (by omega) ρ)⟩

/-- The witnesses of the padded formulas are quasi-polynomially long. -/
private theorem exists_padLength_le {ρ : ℕ} (hρ : 0 < ρ) :
    ∃ B, ∀ w, R.tableLen (padOk ρ) w + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) ^ B := by
  obtain ⟨D, A, hA⟩ := R.exists_degree_tableBits
  refine ⟨ρ * D + A + 2, fun w => ?_⟩
  by_cases hok : padOk ρ w = true
  · obtain ⟨hu, hx⟩ := padOk_bounds hρ hok
    have htab : QuasiPolyBound (Nat.log 2 w.length + 1) (2 ^ R.tableBits (unframe w))
        (ρ * D + A) := by
      have h1 : A * ((unframe w).length + 1) ^ D ≤ A * ((Nat.log 2 w.length + 1) ^ ρ) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx D)
      have h2 : A * ((Nat.log 2 w.length + 1) ^ ρ) ^ D ≤
          (Nat.log 2 w.length + 1) ^ (ρ * D + A) := by
        rw [← pow_mul]
        exact Nat.mul_pow_le_pow_of_add_le hu (by omega)
      exact Nat.pow_le_pow_right (by norm_num) (((hA _).trans h1).trans h2)
    simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hok, ↓reduceIte]
    exact QuasiPolyBound.mono hu (htab.add hu (QuasiPolyBound.const hu 1)) (by omega)
  · simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hok, Bool.false_eq_true,
      ↓reduceIte]
    exact Nat.one_le_two_pow

/-- A polynomial time bound of the verifier of the padded formulas is quasi-polynomial on
witnesses of the right length. -/
private theorem exists_padTime_le {ρ : ℕ} (hρ : 0 < ρ) {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encPair encBits encBits a).length + 1) ^ d) :
    ∃ C' k, ∀ w y, y.length = R.tableLen (padOk ρ) w →
      T (w, y) ≤ C' * 2 ^ (Nat.log 2 w.length + 1) ^ k := by
  obtain ⟨B, hB⟩ := exists_padLength_le R hρ
  refine ⟨C * 4 ^ d + 1, max C (max B 1 + 2 + d) + 1, fun w y hy => ?_⟩
  have hT' := hT (w, y)
  by_cases hu : Nat.log 2 w.length + 1 < 2
  · have hw1 : w.length ≤ 1 := by
      by_contra h
      have := Nat.log_pos (b := 2) (n := w.length) (by norm_num) (by omega)
      omega
    have hnot : ¬ padOk ρ w = true := fun h => by
      have := (padOk_bounds hρ h).1
      omega
    have hy0 : y.length = 0 := by
      rw [hy]
      simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hnot, Bool.false_eq_true,
        ↓reduceIte]
    have hX : (encPair encBits encBits (w, y)).length + 1 ≤ 4 := by
      rw [length_encWordCert]
      omega
    calc T (w, y) ≤ C * 4 ^ d := hT'.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX d))
      _ ≤ (C * 4 ^ d + 1) * 2 ^ (Nat.log 2 w.length + 1) ^ (max C (max B 1 + 2 + d) + 1) :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
  · have hu2 : 2 ≤ Nat.log 2 w.length + 1 := by omega
    have hw : w.length + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) _
    have hy' : y.length + 1 ≤ 2 ^ (Nat.log 2 w.length + 1) ^ max B 1 := by
      rw [hy]
      exact QuasiPolyBound.mono hu2 (hB w) (le_max_left _ _)
    have hX := Derandomizer.quasiPolyBound_length_encWordCert hu2 (le_max_right _ _) hw hy'
    have t1 := (QuasiPolyBound.const hu2 C).mul hu2 (hX.pow hu2 d)
    calc T (w, y) ≤ 2 ^ (Nat.log 2 w.length + 1) ^ (max C (max B 1 + 2 + d) + 1) := hT'.trans t1
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

end padding

/-- **Subexponential witnesses for succinct formulas from `NQuasiP ⊆ P/poly`**, a consequence of
[MurrayWilliams2018], Lemma 4.1, by padding (through `easyWitness_of_NQuasiP_subset_PPoly`): if
`NQuasiP ⊆ P/poly`, then for every polynomial-time succinct 3-CNF reduction `R` of a problem `H` and
every `r > 0` there is a `c` such that the formula of every `x ∈ H` is satisfied by the
assignment, with variables read in binary, of a De Morgan circuit of size at most
`c * 2 ^ Nat.nthRoot r |x|`. This is `easyWitness_of_NQuasiP_subset_PPoly` for the verifier of
the satisfying truth tables of the formulas
(`CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on instances `x` padded to length
`2 ^ (Nat.nthRoot (r (K + 1)) |x| + 1)`. -/
theorem subexpWitness_of_NQuasiP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ PPoly)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H) {r : ℕ}
    (hr : 0 < r) :
    ∃ c : ℕ, ∀ x ∈ H, ∃ C : Circuit signature (R.variableBits x) 1,
      C.size ≤ c * 2 ^ Nat.nthRoot r x.length ∧
      (R.formula x).eval (fun v => C.eval interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true := by
  classical
  obtain ⟨K, hK⟩ := easyWitness_of_NQuasiP_subset_PPoly hN
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = r * (K + 1) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; exact Nat.mul_pos hr (by omega)
  have hok := computableInPolyTime_padOk ρ
  obtain ⟨T, S, hTp, -, hO⟩ := (R.computableInPolyTime_tableVerifier hok).exists_computableInO
  obtain ⟨CT, dT, hTle⟩ := hTp.exists_le
  obtain ⟨c, hc⟩ := hK ⟨R.tableLen (padOk ρ), R.tableVerifier (padOk ρ), T, S,
    R.computableInPolyTime_tableLen hok, hO, exists_padLength_le R hρ, exists_padTime_le R hρ hTle⟩
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = c * 2 ^ K + 4 * (ρ + 1) ^ 2 + 2 := ⟨_, rfl⟩
  obtain ⟨W₀, hW₀⟩ : ∃ W₀, W₀ = 2 * (T₀ + 1) ^ ρ + 1 + 2 ^ (T₀ + 1) := ⟨_, rfl⟩
  refine ⟨2 ^ (c * (Nat.log 2 W₀ + 1) ^ K) + 3, fun x hx => ?_⟩
  -- the padded instance `w = frame x ++ false ^ (2 ^ (t + 1))`, `t = |x| ^ (1 / ρ)`
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.nthRoot ρ x.length := ⟨_, rfl⟩
  have hxt : x.length < (t + 1) ^ ρ := by rw [ht]; exact Nat.lt_pow_nthRoot_add_one hρ.ne' _
  have htx : t ^ ρ ≤ x.length := by rw [ht]; exact Nat.pow_nthRoot_le_iff.2 (Or.inl hρ.ne')
  obtain ⟨w, hw⟩ : ∃ w, w = frame x ++ List.replicate (2 ^ (t + 1)) false := ⟨_, rfl⟩
  have hw1 : unframe w = x := by rw [hw, unframe_frame_append]
  have hw2 : (dropFrame w).length = 2 ^ (t + 1) := by
    rw [hw, dropFrame_frame_append, List.length_replicate]
  have hlenw : w.length = 2 * x.length + 1 + 2 ^ (t + 1) := by
    rw [hw, List.length_append, length_frame, List.length_replicate]
  have hpad : padOk ρ w = true := by
    refine decide_eq_true ?_
    rw [hw1, hw2, Nat.log_pow (by norm_num)]
    exact hxt
  subst hw1
  -- an accepted table, so an easy one, and its circuit witness
  obtain ⟨T₁, hT₁, hTV₁⟩ := R.exists_tableVerifier_eq_true hpad hx
  obtain ⟨f, hfc, hfV⟩ := hc w T₁ hT₁ hTV₁
  obtain ⟨C, hCs, hCsat⟩ := R.exists_circuit_of_tableVerifier hpad hfV
  refine ⟨C, (hCs.trans (Nat.add_le_add_right hfc 2)).trans ?_, hCsat⟩
  -- its size
  have hpos : 1 ≤ 2 ^ Nat.nthRoot r (unframe w).length := Nat.one_le_two_pow
  by_cases hsmall : t < T₀
  · have hxW : (unframe w).length ≤ (T₀ + 1) ^ ρ :=
      hxt.le.trans (Nat.pow_le_pow_left (by omega) ρ)
    have h2 : 2 ^ (t + 1) ≤ 2 ^ (T₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hwW : w.length ≤ W₀ := by
      rw [hlenw, hW₀]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hxW) 1) h2
    have h3 : 2 ^ (c * (Nat.log 2 w.length + 1) ^ K) ≤ 2 ^ (c * (Nat.log 2 W₀ + 1) ^ K) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.log_mono_right hwW) 1) _))
    calc 2 ^ (c * (Nat.log 2 w.length + 1) ^ K) + 2
        ≤ (2 ^ (c * (Nat.log 2 W₀ + 1) ^ K) + 3) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ hpos
  · have htT : T₀ ≤ t := not_lt.mp hsmall
    have hτ2 : 2 ≤ t + 1 := by omega
    have hτρ : 4 * (ρ + 1) ^ 2 ≤ t + 1 := by rw [hT₀] at htT; omega
    have hpow : (t + 1) ^ (ρ + 1) ≤ 2 ^ (t + 1) := Nat.pow_le_two_pow (by omega) hτρ
    have h2ρ : 2 * (t + 1) ^ ρ ≤ (t + 1) ^ (ρ + 1) := by
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left _ hτ2
    have hlogw : Nat.log 2 w.length + 1 ≤ t + 2 := by
      have hlt : w.length < 2 ^ (t + 2) := by
        rw [hlenw, show 2 ^ (t + 2) = 2 ^ (t + 1) * 2 from pow_succ 2 (t + 1)]
        omega
      have := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hroot : t ^ (K + 1) ≤ Nat.nthRoot r (unframe w).length := by
      refine (Nat.le_nthRoot_iff hr.ne').2 ?_
      rw [← pow_mul, show (K + 1) * r = ρ by rw [hρdef, mul_comm]]
      exact htx
    have hc2 : c * 2 ^ K ≤ t := by rw [hT₀] at htT; omega
    have hexp : c * (Nat.log 2 w.length + 1) ^ K ≤ Nat.nthRoot r (unframe w).length :=
      calc c * (Nat.log 2 w.length + 1) ^ K ≤ c * (2 * t) ^ K :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) K)
        _ = c * 2 ^ K * t ^ K := by rw [mul_pow, mul_assoc]
        _ ≤ t * t ^ K := Nat.mul_le_mul_right _ hc2
        _ = t ^ (K + 1) := by rw [pow_succ, mul_comm]
        _ ≤ _ := hroot
    have h4 : 2 ^ (c * (Nat.log 2 w.length + 1) ^ K) ≤ 2 ^ Nat.nthRoot r (unframe w).length :=
      Nat.pow_le_pow_right (by norm_num) hexp
    calc 2 ^ (c * (Nat.log 2 w.length + 1) ^ K) + 2
        ≤ 3 * 2 ^ Nat.nthRoot r (unframe w).length := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_left 3 _)

end Cslib.Complexity.EasyWitness.QuasiPoly
