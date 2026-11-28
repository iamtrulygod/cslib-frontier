/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomizer
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.SeedBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow

/-!
# The exponential-time derandomizing language is in `NE`

Let `V` be a verifier of a language in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`) and `U` a
polynomial-time Merlin–Arthur verifier with proofs of length `q` and coin strings of length `p`,
whose tests have at most `S` gates. On the words `w = frame x ++ z` with `|z| = (|x| + 1) ^ 2`, the
derandomizer `Cslib.Complexity.EasyWitness.derandomizer V q p S U` guesses a truth table of
`2 ^ ⌈log₂ (ℓ x)⌉` bits, `ℓ = V.witnessLen`, whose first `ℓ x` bits `V` accepts as a witness for
`x`, and runs `U` on `z` against all seeds of the generator of the table.

The certificates of its language have `2 ^ O(|w|)` bits, and its verifier runs in time `2 ^ O(|w|)`
on them: the check of the table runs `V` in time `2 ^ O(|x|)`, and the seeds of the generator have
length linear in `|z|` (`Cslib.Complexity.EasyWitness.exists_tableSeedLength_le`), since the table
has `O(|x|)` input bits, so they are enumerated within time `2 ^ O(|z|)`. With
`Cslib.Complexity.EasyWitness.NEVerifier.language_mem_NE` this puts the language in `NE`.

## Main definitions

* `Cslib.Complexity.EasyWitness.isPadded`: the words `frame x ++ z` with `|z| = (|x| + 1) ^ D`.
* `Cslib.Complexity.EasyWitness.derandomizer`: the exponential-time derandomizer.

## Main results

* `Cslib.Complexity.EasyWitness.Derandomizer.language_mem_NE`.
-/

open Turing Turing.MultiTapeTM Cslib.Crypto.PRG.NisanWigderson

@[expose] public section

namespace Cslib.Complexity.EasyWitness

/-- Whether `w` is `frame x ++ z` with `|z| = (|x| + 1) ^ D`: the padded words. -/
def isPadded (D : ℕ) (w : List Bool) : Bool :=
  decide ((dropFrame w).length = ((unframe w).length + 1) ^ D)

/-- The padding test is computable in polynomial time. -/
theorem computableInPolyTime_isPadded (D : ℕ) :
    ComputableInPolyTime (isPadded D) encBits encBool :=
  ComputableInPolyTime.unary_eq'
    (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame)
    ((ComputableInPolyTime.unary_pow D).comp (ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.length_bits.comp ComputableInPolyTime.unframe)
      (ComputableInPolyTime.const 1)))

/-- **The exponential-time derandomizer.** Let `V` be a verifier of a language in `NE`, with
witnesses of length `ℓ = V.witnessLen`, and `U` a Merlin–Arthur verifier with proofs of length `q`
and random strings of length `p`, whose tests have at most `S` gates. On the words
`w = frame x ++ z` with `|z| = (|x| + 1) ^ 2`, the tables have `2 ^ ⌈log₂ (ℓ x)⌉` bits and their
first `ℓ x` bits must be accepted by `V` as a witness for `x`; Merlin sends a proof `y` of `q (|z|)`
bits, and Arthur accepts `U (z, y ++ ρ)` on the random string `ρ` of `p (|z|)` bits. All the seeds
of the generator of the table, for tests of `S (|z|)` gates, are enumerated. -/
def derandomizer (V : NEVerifier) (q p S : Polynomial ℕ) (U : List Bool × List Bool → Bool) :
    TableDerandomizer where
  domain := isPadded 2
  tableBits w := Nat.clog 2 (V.witnessLen (unframe w))
  check w T := V.verify (unframe w, T.take (V.witnessLen (unframe w)))
  proofLen w := q.eval (dropFrame w).length
  test w y ρ := U (dropFrame w, y ++ ρ)
  testSize w := S.eval (dropFrame w).length
  coinLen w := p.eval (dropFrame w).length
  seedBits w := tableSeedLength (Nat.clog 2 (V.witnessLen (unframe w)))
    (S.eval (dropFrame w).length) (p.eval (dropFrame w).length)

namespace Derandomizer

variable (V : NEVerifier) (q p S : Polynomial ℕ) (U : List Bool × List Bool → Bool)

/-! ### Polynomial time -/

/-- The length of `|z|`, in unary, is computable in polynomial time. -/
private theorem computableInPolyTime_length_dropFrame :
    ComputableInPolyTime (fun w : List Bool => (dropFrame w).length) encBits encUnary :=
  ComputableInPolyTime.length_bits.comp ComputableInPolyTime.dropFrame

/-- The number of input bits of the tables is computable in unary in polynomial time. -/
private theorem computableInPolyTime_tableBits :
    ComputableInPolyTime (derandomizer V q p S U).tableBits encBits encUnary :=
  ComputableInPolyTime.binary_clog_two.comp
    (V.witnessLen_polyTime.comp ComputableInPolyTime.unframe)

/-- The proof length is computable in polynomial time, in binary. -/
private theorem computableInPolyTime_proofLen :
    ComputableInPolyTime (derandomizer V q p S U).proofLen encBits encNat :=
  ComputableInPolyTime.unary_to_binary.comp ((ComputableInPolyTime.unary_eval q).comp
    computableInPolyTime_length_dropFrame)

/-- Arthur's test is polynomial-time when the Merlin–Arthur verifier is. -/
private theorem computableInPolyTime_test (hU : ComputableInPolyTime U encWordCert encBool) :
    ComputableInPolyTime (fun a : List Bool × List Bool × List Bool =>
      (derandomizer V q p S U).test a.1 a.2.1 a.2.2) (encPair encBits (encPair encBits encBits))
      encBool :=
  hU.comp ((ComputableInPolyTime.dropFrame.comp (ComputableInPolyTime.fst _ _)).prod
    (ComputableInPolyTime.bitsAppend
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))))

/-- The generator, on the instance padded by a unary number: polynomial-time in the instance, the
certificate, the padding and the seed. -/
private theorem computableInPolyTime_generator :
    ComputableInPolyTime
      (fun r : ((List Bool × List Bool) × ℕ) × List Bool =>
        (derandomizer V q p S U).generator r.1.1.1 r.1.1.2 r.2)
      (encPair (encPair encWordCert encUnary) encBits) encBits := by
  have hw : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.1.1)
      (encPair (encPair encWordCert encUnary) encBits) encBits :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hc : ComputableInPolyTime (fun r : ((List Bool × List Bool) × ℕ) × List Bool => r.1.1.2)
      (encPair (encPair encWordCert encUnary) encBits) encBits :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.fst _ _))
  have hz := computableInPolyTime_length_dropFrame.comp hw
  exact computableInPolyTime_tableGeneratorList
    ((ComputableInPolyTime.unary_eval S).comp hz) ((ComputableInPolyTime.unary_eval p).comp hz)
    (ComputableInPolyTime.bitsDropWithInput hc ((ComputableInPolyTime.unary_eval q).comp hz))
    (ComputableInPolyTime.snd _ _)

/-- The number of seed bits is computable in unary in polynomial time. -/
private theorem computableInPolyTime_seedBits :
    ComputableInPolyTime (derandomizer V q p S U).seedBits encBits encUnary :=
  computableInPolyTime_tableSeedLength (computableInPolyTime_tableBits V q p S U)
    ((ComputableInPolyTime.unary_eval S).comp computableInPolyTime_length_dropFrame)
    ((ComputableInPolyTime.unary_eval p).comp computableInPolyTime_length_dropFrame)

/-! ### Bounds -/

/-- The tables have `O(|x|)` input bits. -/
private theorem exists_tableBits_le :
    ∃ B : ℕ, ∀ x : List Bool, Nat.clog 2 (V.witnessLen x) ≤ B * (x.length + 1) := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  exact ⟨B, fun x => Nat.clog_le_of_le_pow (by have := hB x; omega)⟩

/-- A power of a quantity below `2 ^ (M (n + 1))` is `2 ^ O(n)`. -/
private theorem pow_le_two_pow_mul {X M n e : ℕ} (hX : X ≤ 2 ^ (M * (n + 1))) :
    X ^ e ≤ 2 ^ (e * M) * 2 ^ (e * M * n) :=
  calc X ^ e ≤ (2 ^ (M * (n + 1))) ^ e := Nat.pow_le_pow_left hX e
    _ = 2 ^ (e * M) * 2 ^ (e * M * n) := by rw [← Nat.pow_mul, ← pow_add]; congr 1; ring

/-- **The certificates are exponentially long.** -/
theorem exists_certLength_le :
    ∃ B, ∀ w, (derandomizer V q p S U).certLength w + 1 ≤ 2 ^ (B * (w.length + 1)) := by
  obtain ⟨Cq, dq, hq⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval q)
  obtain ⟨A, hA⟩ := exists_tableBits_le V
  refine ⟨Cq + dq + A + 2, fun w => ?_⟩
  by_cases hok : isPadded 2 w = true
  · simp only [TableDerandomizer.certLength, derandomizer, hok, ↓reduceIte]
    have hlen := length_unframe_add_dropFrame_le w
    have hzn : (dropFrame w).length ≤ w.length := by omega
    have htb : Nat.clog 2 (V.witnessLen (unframe w)) ≤ A * (w.length + 1) :=
      (hA _).trans (Nat.mul_le_mul_left _ (by omega))
    have hq' : q.eval (dropFrame w).length ≤ Cq * 2 ^ (dq * w.length) :=
      (hq _).trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) dq).trans
        (Nat.succ_pow_le_two_pow_mul _ _)))
    set n := w.length
    set E := 2 ^ ((Cq + dq + A) * (n + 1)) with hE
    have hE' : ∀ e, e ≤ (Cq + dq + A) * (n + 1) → 2 ^ e ≤ E := fun e he =>
      Nat.pow_le_pow_right (by norm_num) he
    have e1 : Cq * 2 ^ (dq * n) ≤ E :=
      calc Cq * 2 ^ (dq * n) ≤ 2 ^ Cq * 2 ^ (dq * n) :=
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ = 2 ^ (Cq + dq * n) := (pow_add _ _ _).symm
        _ ≤ E := hE' _ (by nlinarith)
    have e2 : 2 ^ Nat.clog 2 (V.witnessLen (unframe w)) ≤ E := hE' _ (htb.trans (by nlinarith))
    have e3 : 1 ≤ E := Nat.one_le_two_pow
    have e4 : E * 4 ≤ 2 ^ ((Cq + dq + A + 2) * (n + 1)) :=
      calc E * 4 = 2 ^ ((Cq + dq + A) * (n + 1) + 2) := by rw [hE, pow_add]; norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    linarith
  · simp only [TableDerandomizer.certLength, derandomizer, hok, Bool.false_eq_true, ↓reduceIte]
    exact Nat.one_le_two_pow

/-- A certificate of right length makes the encoded pair `2 ^ O(|w|)` long. -/
private theorem length_encWordCert_le {M : ℕ} (hM : 1 ≤ M) (w c : List Bool)
    (hc : c.length + 1 ≤ 2 ^ (M * (w.length + 1))) :
    (encWordCert (w, c)).length + 1 ≤ 2 ^ ((M + 1) * (w.length + 1)) := by
  rw [length_encWordCert]
  set n := w.length
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 * (n + 1) ≤ 2 ^ (M * (n + 1)) :=
    calc 2 * (n + 1) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (n + 1) := (pow_succ' 2 n).symm
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  calc 2 * n + 1 + c.length + 1 ≤ 2 ^ (M * (n + 1)) + 2 ^ (M * (n + 1)) := by omega
    _ = 2 ^ (M * (n + 1) + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ ((M + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **The seed length is linear in the length of the word**, on the words that pass the length
test: the tables have `O(|x|)` input bits, whose square is `O(|z|)`. -/
private theorem exists_seedBits_le :
    ∃ k : ℕ, ∀ w : List Bool, isPadded 2 w = true →
      (derandomizer V q p S U).seedBits w ≤ k * (w.length + 1) := by
  obtain ⟨AS, dS, hS⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval S)
  obtain ⟨Ap, dp, hp⟩ := polynomiallyBounded_iff_le.mp (PolynomiallyBounded.polynomial_eval p)
  obtain ⟨B, hB⟩ := exists_tableBits_le V
  obtain ⟨A, hA⟩ : ∃ A, A = B ^ 2 + B + AS + dS + Ap + dp + 1 := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ := exists_tableSeedLength_le A
  refine ⟨k0, fun w hok => ?_⟩
  have hz : (dropFrame w).length = ((unframe w).length + 1) ^ 2 := of_decide_eq_true hok
  have hlen := length_unframe_add_dropFrame_le w
  set N := (dropFrame w).length with hN
  set b := Nat.clog 2 (V.witnessLen (unframe w))
  have hb : b ≤ B * ((unframe w).length + 1) := hB _
  have hx1 : (unframe w).length + 1 ≤ N := by
    rw [hz]
    exact Nat.le_self_pow (by norm_num) _
  have hmono : ∀ e, e ≤ A → (N + 1) ^ e ≤ (N + 1) ^ A :=
    fun e he => Nat.pow_le_pow_right (by omega) he
  have hb2 : b ^ 2 ≤ A * (N + 1) :=
    calc b ^ 2 ≤ (B * ((unframe w).length + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
      _ = B ^ 2 * N := by rw [mul_pow, hz]
      _ ≤ A * (N + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ N)
  have hb1 : b ≤ A * (N + 1) ^ A :=
    hb.trans (Nat.mul_le_mul (by omega) ((hx1.trans (Nat.le_succ N)).trans
      (Nat.le_self_pow (by omega) _)))
  have hseed := hk0 b (S.eval N) (p.eval N) N hb2 hb1
    ((hS N).trans (Nat.mul_le_mul (by omega) (hmono dS (by omega))))
    ((hp N).trans (Nat.mul_le_mul (by omega) (hmono dp (by omega))))
  refine hseed.trans (Nat.mul_le_mul_left _ ?_)
  omega

/-- **The verifier runs in time `2 ^ O(|w|)` on certificates of the right length.** -/
theorem exists_time_le (hU : ComputableInPolyTime U encWordCert encBool) :
    ∃ (T S' : List Bool × List Bool → ℕ),
      ComputableInO (fun a : List Bool × List Bool => (derandomizer V q p S U).accepts a.1 a.2)
        encWordCert encBool T S' ∧
      ∃ C k : ℕ, ∀ w c : List Bool, c.length = (derandomizer V q p S U).certLength w →
        T (w, c) ≤ C * 2 ^ (k * w.length) := by
  set A := derandomizer V q p S U
  have hp' : ComputableInPolyTime A.proofLen encBits encNat := computableInPolyTime_proofLen ..
  obtain ⟨TG, SG, Cc, dc, hcheck, hTcle⟩ := A.exists_computableInO_check (ℓ := V.witnessLen)
    (fun _ _ => rfl) hp' V.witnessLen_polyTime V.verify_computableInO
  obtain ⟨T, S', C, d, Cs, Ds, hO, hT⟩ := A.exists_computableInO_accepts
    (computableInPolyTime_isPadded 2) hcheck
    (A.computableInPolyTime_arthurOnCert hp' (computableInPolyTime_test V q p S U hU))
    (fun b σ => A.generator b.1.1 b.1.2 σ) (computableInPolyTime_generator V q p S U)
    (fun _ _ _ => rfl) (computableInPolyTime_seedBits V q p S U)
  obtain ⟨B, hB⟩ := exists_certLength_le V q p S U
  obtain ⟨k0, hk0⟩ := exists_seedBits_le V q p S U
  obtain ⟨CV, kV, hTV⟩ := V.time_le
  set d' := max d dc
  refine ⟨T, S', hO, C * 2 ^ (d' * (B + 2)) + Cc * 2 ^ (d' * (B + 2)) + CV +
    Cs * 2 ^ (Ds * k0) * 2 ^ (Ds * (B + 2)), d' * (B + 2) + Ds * k0 + Ds * (B + 2) + kV,
    fun w c hc => ?_⟩
  set n := w.length with hn
  set P := 2 ^ ((d' * (B + 2) + Ds * k0 + Ds * (B + 2) + kV) * n) with hP
  have hcB : c.length + 1 ≤ 2 ^ ((B + 1) * (n + 1)) := by
    rw [hc]
    exact (hB w).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
  have hX := length_encWordCert_le (by omega) w c hcB
  have hT' := hT w c
  have hTc' := hTcle (w, c)
  generalize hXdef : (encWordCert (w, c)).length + 1 = X at hX hT' hTc'
  have hX1 : 1 ≤ X := by omega
  have hd : X ^ d ≤ X ^ d' := Nat.pow_le_pow_right hX1 (le_max_left _ _)
  have hdc : X ^ dc ≤ X ^ d' := Nat.pow_le_pow_right hX1 (le_max_right _ _)
  have hP1 : X ^ d' ≤ 2 ^ (d' * (B + 2)) * 2 ^ (d' * (B + 2) * n) := pow_le_two_pow_mul hX
  have hP2 : X ^ Ds ≤ 2 ^ (Ds * (B + 2)) * 2 ^ (Ds * (B + 2) * n) := pow_le_two_pow_mul hX
  have a1 : 2 ^ (d' * (B + 2) * n) ≤ P := Nat.pow_le_pow_right (by norm_num)
    (Nat.mul_le_mul_right _ (by omega))
  have t1 : ∀ C' : ℕ, C' * X ^ d' ≤ (C' * 2 ^ (d' * (B + 2))) * P := fun C' =>
    calc C' * X ^ d' ≤ C' * (2 ^ (d' * (B + 2)) * 2 ^ (d' * (B + 2) * n)) :=
          Nat.mul_le_mul_left _ hP1
      _ ≤ C' * (2 ^ (d' * (B + 2)) * P) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a1)
      _ = _ := by ring
  have hC1 := (Nat.mul_le_mul_left C hd).trans (t1 C)
  have hC2 := (Nat.mul_le_mul_left Cc hdc).trans (t1 Cc)
  by_cases hok : isPadded 2 w = true
  · change T (w, c) ≤ _ + if isPadded 2 w = true then _ else 0 at hT'
    simp only [hok, ↓reduceIte] at hT'
    -- the run of `V` on the witness in the table
    have hlenT : (A.table w c).length = 2 ^ A.tableBits w := A.length_table hok hc
    have hy : ((A.table w c).take (V.witnessLen (unframe w))).length =
        V.witnessLen (unframe w) := by
      rw [List.length_take, hlenT]
      exact Nat.min_eq_left (Nat.le_pow_clog (by norm_num) _)
    have tV : V.time (unframe w, (A.table w c).take (V.witnessLen (unframe w))) ≤ CV * P :=
      (hTV _ _ hy).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
        (Nat.mul_le_mul (by omega) (length_unframe_le w))))
    have hs := hk0 w hok
    have e1 : 2 ^ (Ds * A.seedBits w) ≤ 2 ^ (Ds * k0) * 2 ^ (Ds * k0 * n) :=
      calc 2 ^ (Ds * A.seedBits w) ≤ 2 ^ (Ds * (k0 * (n + 1))) :=
            Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hs)
        _ = _ := by rw [← pow_add]; congr 1; ring
    have a2 : 2 ^ (Ds * k0 * n) * 2 ^ (Ds * (B + 2) * n) ≤ P := by
      rw [← pow_add, show Ds * k0 * n + Ds * (B + 2) * n = (Ds * k0 + Ds * (B + 2)) * n by ring]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
    have t2 : Cs * 2 ^ (Ds * A.seedBits w) * X ^ Ds ≤
        (Cs * 2 ^ (Ds * k0) * 2 ^ (Ds * (B + 2))) * P :=
      calc Cs * 2 ^ (Ds * A.seedBits w) * X ^ Ds
          ≤ Cs * (2 ^ (Ds * k0) * 2 ^ (Ds * k0 * n)) *
            (2 ^ (Ds * (B + 2)) * 2 ^ (Ds * (B + 2) * n)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ e1) hP2
        _ = (Cs * 2 ^ (Ds * k0) * 2 ^ (Ds * (B + 2))) *
            (2 ^ (Ds * k0 * n) * 2 ^ (Ds * (B + 2) * n)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ a2
    calc T (w, c) ≤ C * X ^ d + (TG (w, c) +
          V.time (unframe w, (A.table w c).take (V.witnessLen (unframe w))) +
          Cs * 2 ^ (Ds * A.seedBits w) * X ^ Ds) := hT'
      _ ≤ (C * 2 ^ (d' * (B + 2))) * P + ((Cc * 2 ^ (d' * (B + 2))) * P + CV * P +
          (Cs * 2 ^ (Ds * k0) * 2 ^ (Ds * (B + 2))) * P) := by
        have := (hTc'.trans (Nat.mul_le_mul_left _ hdc)).trans (t1 Cc)
        omega
      _ = _ := by ring
  · change T (w, c) ≤ _ + if isPadded 2 w = true then _ else 0 at hT'
    simp only [hok, Bool.false_eq_true, ↓reduceIte] at hT'
    calc T (w, c) ≤ C * X ^ d + 0 := hT'
      _ ≤ (C * 2 ^ (d' * (B + 2))) * P := by omega
      _ ≤ _ := by
        rw [add_mul, add_mul, add_mul]
        omega

/-- **The exponential-time derandomizing language is in `NE`.** -/
theorem language_mem_NE (hU : ComputableInPolyTime U encWordCert encBool) :
    (derandomizer V q p S U).language ∈ NE encBits := by
  obtain ⟨T, S', hO, C, k, hT⟩ := exists_time_le V q p S U hU
  obtain ⟨B, hB⟩ := exists_certLength_le V q p S U
  let W : NEVerifier :=
    { witnessLen := (derandomizer V q p S U).certLength
      verify := fun a => (derandomizer V q p S U).accepts a.1 a.2
      time := T
      space := S'
      witnessLen_polyTime := (derandomizer V q p S U).computableInPolyTime_certLength
        (computableInPolyTime_isPadded 2) (computableInPolyTime_proofLen ..)
        (computableInPolyTime_tableBits ..)
      verify_computableInO := hO
      witnessLen_lt := ⟨B, hB⟩
      time_le := ⟨C, k, hT⟩ }
  have h : (derandomizer V q p S U).language = W.language :=
    Set.ext fun w => (W.mem_language_iff w).symm
  rw [h]
  exact W.language_mem_NE

end Derandomizer

end Cslib.Complexity.EasyWitness
