/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.DerandomizerAgree
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardTable
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.ArthurTestSize
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.Budget
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.QuasiPoly.DerandomizerSize
import CslibFrontier.Computability.Circuit.Boolean.PPoly
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Foundations.Data.Nat.Power

/-!
# Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness

The derandomization step of the easy-witness lemma for `NQuasiP`
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, after
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. Suppose that
`NQuasiP ⊆ P/poly`, and let `M` be a quasi-polynomial Merlin–Arthur protocol with advice
(`Cslib.Complexity.EasyWitness.QuasiPoly.QPMA`) and `s₂` a length map with
`n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k`. There is an exponent `K`, fixed by `M` and `k`, with the
following property. Let `V` be a verifier of a language in `NQuasiP`
(`Cslib.Complexity.EasyWitness.QuasiPolyVerifier`), with witnesses of length `ℓ x`. If for every
`c` some instance `x` has an accepted witness, but none that is the truth table of a function with
at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then the language of `M` has circuits of polynomial
size at both the lengths `n` and `s₂ n`, for unboundedly many `n`.

A hard `x` of length `m` fixes `n = m + 2`. The language of the derandomizer
`Cslib.Complexity.EasyWitness.QuasiPoly.derandomizer` agrees with the protocol at all lengths `n'`
between `n` and `s₂ n`: Arthur's tests there have `2 ^ (K₁ (log₂ n' + 1) ^ K₂)` gates
(`Cslib.Complexity.EasyWitness.QuasiPoly.exists_test_le`) and at most `2 ^ (log₂ n' + 1) ^ M.k`
coins, with `log₂ n' + 1 ≤ (log₂ m + 2) ^ k + 1`, so the generator needs hardness
`2 ^ ((log₂ m + 1) ^ K)` (`Cslib.Complexity.EasyWitness.QuasiPoly.exists_F_exponent`), and every
table that the check accepts has it. The language is in `NQuasiP`, hence has polynomial-size
circuits, and fixing the prefix `frame x ++ frame (M.advice n')` gives circuits for the protocol.

## Main results

* `Cslib.Complexity.EasyWitness.QuasiPoly.exists_frequently_small_pair_of_hardWitnesses`.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time
  vs. probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
-/

open Turing Turing.MultiTapeTM Cslib.Circuits Cslib.Circuits.Boolean
  Cslib.Crypto.PRG.NisanWigderson Finset

public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- **Derandomizing quasi-polynomial Merlin–Arthur with a guessed hard witness**
[Murray and Williams, 2018][MurrayWilliams2018], Lemma 4.1, after
[Impagliazzo, Kabanets and Wigderson, 2002][ImpagliazzoKabanetsWigderson2002]. If
`NQuasiP ⊆ P/poly`, then for every quasi-polynomial Merlin–Arthur protocol `M` with advice and every
length map `s₂` with `n ≤ s₂ n ≤ 2 ^ (log₂ n + 1) ^ k` there is an exponent `K` such that the
following holds for every verifier `V` of a language in `NQuasiP`, with witnesses of length `ℓ x`.
If for every `c` some `x` has an accepted witness but no accepted witness that is (the first `ℓ x`
bits of) the truth table of a function with at most `2 ^ (c (log₂ |x| + 1) ^ K)` gates, then for
some `C` and `e` the language of `M` has circuits of size `C (n + 1) ^ e` at both the lengths `n`
and `s₂ n`, for unboundedly many `n`. -/
theorem exists_frequently_small_pair_of_hardWitnesses
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NQuasiP encBits → L ∈ PPoly)
    (M : QPMA) {s₂ : ℕ → ℕ} {k : ℕ}
    (hs₂ : ∀ n, n ≤ s₂ n ∧ s₂ n ≤ 2 ^ (Nat.log 2 n + 1) ^ k) :
    ∃ K : ℕ, ∀ V : QuasiPolyVerifier,
      (∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
        ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
          complexity interpretation (single f) ≤ 2 ^ (c * (Nat.log 2 x.length + 1) ^ K) →
          V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true) →
      ∃ C e : ℕ, ∀ N₀ : ℕ, ∃ n ≥ N₀,
        complexity interpretation (single (M.language.slice n)) ≤ C * (n + 1) ^ e ∧
        complexity interpretation (single (M.language.slice (s₂ n))) ≤ C * (s₂ n + 1) ^ e := by
  classical
  obtain ⟨K₁, K₂, hTest⟩ := exists_test_le M
  obtain ⟨cG, hfool⟩ := exists_tableGenerator_fools
  obtain ⟨e₀, -, hF⟩ := exists_F_exponent cG K₁ K₂ M.k k
  refine ⟨e₀, fun V hfail => ?_⟩
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨c₀, hsl⟩ := tableSeedLength_le
  obtain ⟨eP, hP⟩ := exists_seed_exponent c₀ B K₁ K₂ M.k hsl
  obtain ⟨eΛ, heΛ⟩ : ∃ eΛ, eΛ = eP + (K₂ + K₁) + M.k := ⟨_, rfl⟩
  have hΛS : ∀ n, logBudget K₁ K₂ n ≤ seedBudget K₁ eΛ n := logBudget_le_seedBudget (by omega)
  have hΛm : ∀ n, M.coinLen n ≤ 2 ^ seedBudget K₁ eΛ n :=
    coinLen_le_two_pow_seedBudget M (by omega)
  set A := derandomizer M V (logBudget K₁ K₂) (seedBudget K₁ eΛ)
  have hmem : A.language ∈ NQuasiP encBits :=
    Derandomizer.language_mem_NQuasiP M V _ _ (computableInPolyTime_logBudget K₁ K₂)
      (computableInPolyTime_seedBudget K₁ eΛ) hΛS hΛm (seedBudget_le K₁ eΛ)
  obtain ⟨C', d', hC'⟩ := polynomiallyBounded_iff_le.mp (mem_PPoly.mp (hN _ hmem))
  set K' := max M.k 1
  refine ⟨C' * 5 ^ d' + 2, K' * d', fun N₀ => ?_⟩
  -- a hard instance of length at least `N₁`
  obtain ⟨N₁, hN₁⟩ : ∃ N₁, N₁ = max (max N₀ 2) (2 ^ (4 * (B + 1) ^ 2)) := ⟨_, rfl⟩
  obtain ⟨x, ⟨y₀, hy₀, hVy₀⟩, hxlen, hxhard⟩ := exists_large_hard
    (H := {x | ∃ y, y.length = V.witnessLen x ∧ V.verify (x, y) = true})
    (E := fun x s => ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
      complexity interpretation (single f) ≤ s ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true)
    (fun x ⟨y, hy, hVy⟩ => by
      obtain ⟨T, hT, hTy⟩ := exists_take_eq hy
      refine ⟨_, MCSP.tableFunction _ T, le_rfl, ?_⟩
      rw [MCSP.ofFn_truthTable_tableFunction hT, hTy]
      exact hVy)
    (fun _ _ _ hs ⟨f, hf, hfV⟩ => ⟨f, hf.trans hs, hfV⟩)
    (s := fun c x => 2 ^ (c * (Nat.log 2 x.length + 1) ^ e₀))
    (fun c x => (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_right (by norm_num)
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega)))))
    (fun c c' x hc => Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hc))
    (fun c => by
      obtain ⟨x, y, hy, hVy, hx⟩ := hfail c
      exact ⟨x, ⟨y, hy, hVy⟩, fun ⟨f, hf, hfV⟩ => hx f hf hfV⟩) 1 N₁
  obtain ⟨m, hm⟩ : ∃ m, m = x.length := ⟨_, rfl⟩
  have hmN : max (max N₀ 2) (2 ^ (4 * (B + 1) ^ 2)) ≤ m := by rw [← hN₁, hm]; exact hxlen
  simp only [max_le_iff] at hmN
  obtain ⟨⟨hN₀m, hm2⟩, hmB⟩ := hmN
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Nat.log 2 m + 1 := ⟨_, rfl⟩
  have hτ2 : 2 ≤ τ := by
    have : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hτB : 4 * (B + 1) ^ 2 ≤ τ := by
    have := Nat.le_log_of_pow_le (b := 2) (by norm_num) hmB
    omega
  -- the tables have inputs of at most `τ ^ B ≤ 2 ^ τ` bits
  have hclog : Nat.clog 2 (V.witnessLen x) ≤ τ ^ B := by
    refine Nat.clog_le_of_le_pow ?_
    have := hB x
    rw [← hm, ← hτ] at this
    omega
  have hb2 : Nat.clog 2 (V.witnessLen x) ≤ 2 ^ τ :=
    hclog.trans ((Nat.pow_le_pow_right (by omega) (Nat.le_succ B)).trans
      (Nat.pow_le_two_pow (by omega) hτB))
  -- the main estimate at a length `n'` between `m + 2` and `s₂ (m + 2)`
  have hlogn : Nat.log 2 (m + 2) + 1 ≤ τ + 1 := by
    have h1 : m + 2 ≤ m * 2 := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_mul_base (by norm_num) (by omega)] at h2
    omega
  have hmain : ∀ n' : ℕ, m + 2 ≤ n' → n' ≤ s₂ (m + 2) →
      complexity interpretation (single (M.language.slice n')) ≤
        (C' * 5 ^ d' + 2) * (n' + 1) ^ (K' * d') := by
    intro n' hn' hn's
    have hW : Nat.log 2 n' + 1 ≤ (τ + 1) ^ k + 1 := by
      have h1 : n' ≤ 2 ^ (τ + 1) ^ k :=
        hn's.trans ((hs₂ _).2.trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_left hlogn k)))
      have h2 := (Nat.log_mono_right (b := 2) h1).trans (Nat.log_pow (by norm_num) _).le
      omega
    have hagree : ∀ z : List Bool, z.length = n' →
        (Derandomizer.word x (M.advice z.length) z ∈ A.language ↔ z ∈ M.language) := by
      intro z hz
      obtain ⟨w, hw⟩ : ∃ w, w = Derandomizer.word x (M.advice z.length) z := ⟨_, rfl⟩
      have hw1 : unframe w = x := by rw [hw, Derandomizer.unframe_word]
      have hw2 : Derandomizer.instOf w = z := by rw [hw, Derandomizer.instOf_word]
      have hw3 : Derandomizer.adviceOf w = M.advice (Derandomizer.instOf w).length := by
        rw [hw, Derandomizer.adviceOf_word, Derandomizer.instOf_word]
      rw [← hw]
      subst hw1 hw2
      clear hw
      have hu2 : 2 ≤ Nat.log 2 (Derandomizer.instOf w).length + 1 := by
        have : 1 ≤ Nat.log 2 (Derandomizer.instOf w).length :=
          Nat.le_log_of_pow_le (by norm_num) (by omega)
        omega
      have hok : A.domain w = true := decide_eq_true (by rw [← hm]; omega)
      have htest : ∀ π : BitString (A.proofLen w), ∀ r : BitString (A.coinLen w),
          A.test w (List.ofFn π) (List.ofFn r) =
            M.arthur (Derandomizer.instOf w,
              M.advice (Derandomizer.instOf w).length, List.ofFn π, List.ofFn r) :=
        fun π r => by rw [← hw3]; rfl
      refine A.mem_language_iff hfool hok ?_ (fun π => ?_) (fun T hT hchk => ?_) ?_
        (fun hzK => ?_) (fun hzK π => ?_)
      · -- enough seed bits
        have hτz : τ ≤ Nat.log 2 (Derandomizer.instOf w).length + 1 := by
          rw [hτ]
          exact Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1
        have hbb : Nat.clog 2 (V.witnessLen (unframe w)) ≤
            (Nat.log 2 (Derandomizer.instOf w).length + 1) ^ B :=
          hclog.trans (Nat.pow_le_pow_left hτz B)
        have hmm : M.coinLen (Derandomizer.instOf w).length ≤
            2 ^ (Nat.log 2 (Derandomizer.instOf w).length + 1) ^ M.k :=
          (Nat.le_add_left _ _).trans (M.len_le _)
        exact (hP _ hu2 _ _ _ hbb le_rfl hmm).trans (pow_le_seedBudget K₁ _ (by omega))
      · -- small tests
        simp only [htest]
        exact hTest _ π (by omega)
      · -- every table that passes the check is hard
        have hx := lt_complexity_tableFunction_of_take
          (P := fun t => V.verify (unframe w, t) = true)
          (s := 2 ^ (1 * (Nat.log 2 (unframe w).length + 1) ^ e₀))
          (fun f hf hfV => hxhard ⟨f, hf, hfV⟩) hT hchk
        have hW' : Nat.log 2 (Derandomizer.instOf w).length + 1 ≤ (τ + 1) ^ k + 1 := by
          rw [hz]
          exact hW
        refine lt_of_le_of_lt ?_ hx
        rw [one_mul, ← hm, ← hτ]
        have hlb : logBudget K₁ K₂ (Derandomizer.instOf w).length ≤
            K₁ * ((τ + 1) ^ k + 1) ^ K₂ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW' K₂)
        have hcb : M.coinLen (Derandomizer.instOf w).length ≤ 2 ^ ((τ + 1) ^ k + 1) ^ M.k :=
          ((Nat.le_add_left _ _).trans (M.len_le _)).trans
            (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hW' _))
        have h1 := hardness_le_two_pow (cG := cG) hb2 hlb hcb le_rfl le_rfl
        exact (Nat.le_add_right _ 2).trans
          (h1.trans (Nat.pow_le_pow_right (by norm_num) (hF τ hτ2)))
      · -- an accepted witness gives a table
        obtain ⟨T, hT, hTy⟩ := exists_take_eq hy₀
        refine ⟨T, hT, ?_⟩
        change V.verify (unframe w, T.take (V.witnessLen (unframe w))) = true
        rw [hTy]
        exact hVy₀
      · -- completeness
        obtain ⟨π, hπ⟩ : ∃ π : BitString (A.proofLen w), ∀ ρ : BitString (A.coinLen w),
              M.arthur (Derandomizer.instOf w, M.advice (Derandomizer.instOf w).length,
                List.ofFn π, List.ofFn ρ) = true := (M.mem_language_iff _).1 hzK
        refine ⟨π, ?_⟩
        have hall : #{r : BitString (A.coinLen w) | A.test w (List.ofFn π) (List.ofFn r) = true} =
            2 ^ A.coinLen w := by
          rw [Finset.filter_true_of_mem fun (r : BitString (A.coinLen w)) _ =>
            (htest π r).trans (hπ r)]
          simp
        omega
      · -- soundness
        simp only [htest]
        exact M.card_le_of_notMem_language hzK π
    -- the circuit for the prefix
    have hadv : (M.advice n').length ≤ (n' + 1) ^ K' :=
      (M.advice_le n').trans ((Nat.pow_le_pow_left (by
        have := Nat.log_le_self 2 n'
        omega) _).trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have hn1 : n' + 1 ≤ (n' + 1) ^ K' := Nat.le_self_pow (by omega) _
    exact complexity_slice_le_of_prefix_of_le (frame x ++ frame (M.advice n'))
      (fun z hz => by
        have := (hagree z hz).symm
        rw [hz] at this
        rw [List.append_assoc]
        exact this) hC'
      (by rw [List.length_append, length_frame, length_frame, ← hm]; omega)
  exact ⟨m + 2, by omega, hmain _ le_rfl (hs₂ _).1, hmain _ (hs₂ _).1 le_rfl⟩

end Cslib.Complexity.EasyWitness.QuasiPoly
