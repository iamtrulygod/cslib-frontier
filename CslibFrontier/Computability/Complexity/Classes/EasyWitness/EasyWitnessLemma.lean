/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.Derandomization
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.FormulaVerifier
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.HardPSPACE
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.PSPACEinMA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic

/-!
# The easy-witness lemma

**The easy-witness lemma** of Impagliazzo, Kabanets and Wigderson
([ImpagliazzoKabanetsWigderson2002]; [MurrayWilliams2018], Lemma 1.1)
(`Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`, then every
verifier `V` of a language in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier`) has easy witnesses:
there is a `c` such that every instance `x` with a witness that `V` accepts has an accepted witness
made of the first `ℓ x` bits of the truth table of a De Morgan circuit with at most
`c * (|x| + 1) ^ c` gates.

Suppose not. Then `NEXP ⊆ P/poly` gives `PSPACE ⊆ P/poly`, hence `PSPACE ⊆ MA`
(`PSPACE_subset_MA_of_PSPACE_subset_PPoly`); the instances without easy witnesses give, for
every language in `MA`, circuits of size `C (n + 1) ^ c₀` at infinitely many lengths, for one
exponent `c₀` (`frequently_small_of_hardWitnesses`); and some language in `PSPACE` needs more
than `(n + 1) ^ (c₀ + 1)` gates at all large lengths (`exists_mem_PSPACE_eventually_lt`), which is
a contradiction.

For the formulas of a polynomial-time succinct 3-CNF reduction `R` of a problem `H`, the lemma
applied to the verifier of the satisfying truth tables of the formula of `x`
(`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on the instances `x`
padded to length `(|x| + 1) ^ D`, gives witness circuits of polynomial size
(`Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`), the form that the proof of
`NEXP ⊄ ACC⁰` uses.

## Main results

* `Cslib.Complexity.EasyWitness.easyWitness_of_NEXP_subset_PPoly`: the easy-witness lemma.
* `Cslib.Complexity.EasyWitness.succinctWitness_of_NEXP_subset_PPoly`: polynomial-size witness
  circuits for succinct formulas.

## References

* [R. Impagliazzo, V. Kabanets, A. Wigderson, *In search of an easy witness: exponential time vs.
  probabilistic polynomial time*][ImpagliazzoKabanetsWigderson2002]
* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

open Circuits Circuits.Boolean Filter

/-- **The easy-witness lemma** ([ImpagliazzoKabanetsWigderson2002]; [MurrayWilliams2018],
Lemma 1.1). If `NEXP ⊆ P/poly`, then for every verifier `V` of a language in `NE`, with witnesses
of length `ℓ x`, there is a `c` such that every `x` with a witness `y` that `V` accepts has an
accepted witness made of the first `ℓ x` bits of the truth table of a Boolean function on
`⌈log₂ (ℓ x)⌉` inputs with at most `c * (|x| + 1) ^ c` gates.

[MurrayWilliams2018], Lemma 1.1, states the lemma of [ImpagliazzoKabanetsWigderson2002] as: if
`NTIME[2 ^ n]` has circuits of size `s(n)`, there is a `k` such that every yes-instance of every
verifier for every problem in `NTIME[2 ^ n]` has a witness of length `O(2 ^ n)` that is the truth
table of a circuit of size `s(s(n ^ k) ^ k) ^ k`; verifiers and witness circuits are those of
their Definition 2.2. This theorem differs as follows.

* The hypothesis is `NEXP ⊆ P/poly`, the case of polynomial `s`, as in
  [ImpagliazzoKabanetsWigderson2002].
* A verifier (`Cslib.Complexity.EasyWitness.NEVerifier`) is a function `V` of the instance and a
  witness of length exactly `ℓ x < 2 ^ O(|x|)`, with `ℓ` computable in polynomial time into binary,
  computable on multi-tape machines in time `2 ^ O(|x|)` on witnesses of that length. So the
  problems are those of `NE = ⋃ₖ NTIME[2 ^ (k n)]`, which contains `NTIME[2 ^ n]`; Definition 2.2
  instead lets witnesses have any length `O(t(n))` and the verifier run in time `O(|y| + t(|x|))`.
* The size bound `c (|x| + 1) ^ c` depends on `V`; in Lemma 1.1, at polynomial `s`, its exponent
  is the same for all verifiers.
* Circuits are De Morgan circuits (`Cslib.Circuits.Boolean.signature`), measured by their number
  of gates. A witness circuit is a Boolean function whose truth table, in the order of
  `MCSP.truthTable` (input `j` is bit `j` of the position, least significant first) and cut to
  `ℓ x` bits, is an accepted witness; Definition 2.2 of [MurrayWilliams2018] instead completes the
  witness by `1 0 ⋯ 0` to a power of two and reads the inputs in lexicographic order. -/
theorem easyWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    (V : NEVerifier) :
    ∃ c : ℕ, ∀ x y : List Bool, y.length = V.witnessLen x → V.verify (x, y) = true →
      ∃ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c ∧
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) = true := by
  by_contra hcon
  have hfail : ∀ c : ℕ, ∃ x y : List Bool, y.length = V.witnessLen x ∧ V.verify (x, y) = true ∧
      ∀ f : BooleanFunction (Nat.clog 2 (V.witnessLen x)),
        complexity interpretation (single f) ≤ c * (x.length + 1) ^ c →
        V.verify (x, (List.ofFn (MCSP.truthTable _ f)).take (V.witnessLen x)) ≠ true := by
    intro c
    by_contra hc
    refine hcon ⟨c, fun x y hy hVy => ?_⟩
    by_contra hxf
    exact hc ⟨x, y, hy, hVy, fun f hf hfV => hxf ⟨f, hf, hfV⟩⟩
  obtain ⟨c₀, hsmall⟩ := frequently_small_of_hardWitnesses hN V hfail
  obtain ⟨K, hKP, hKhard⟩ := exists_mem_PSPACE_eventually_lt (c₀ + 1)
  have hS : ∀ L : Language Bool, (L : Set (List Bool)) ∈ PSPACE encBits → L ∈ PPoly :=
    fun L hL => hN L (EXP_subset_NEXP (PSPACE_subset_EXP hL))
  obtain ⟨C, hC⟩ := hsmall K (PSPACE_subset_MA_of_PSPACE_subset_PPoly hS hKP)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hKhard
  obtain ⟨n, hn, hle⟩ := hC (max N₁ C)
  have hlt := hN₁ n (le_of_max_le_left hn)
  have hCn : C * (n + 1) ^ c₀ ≤ n * (n + 1) ^ c₀ :=
    Nat.mul_le_mul_right _ (le_of_max_le_right hn)
  have hpow : (n + 1) ^ (c₀ + 1) = n * (n + 1) ^ c₀ + (n + 1) ^ c₀ := by ring
  have hpos : 1 ≤ (n + 1) ^ c₀ := Nat.one_le_pow _ _ (by omega)
  omega

/-! ### Succinct formulas -/

/-- A polynomial time bound of a verifier is exponential on witnesses of exponential length. -/
private theorem exists_time_le_of_polyTime {ℓ : List Bool → ℕ} {B : ℕ}
    (hℓ : ∀ w, ℓ w + 1 ≤ 2 ^ (B * (w.length + 1))) {T : List Bool × List Bool → ℕ} {C d : ℕ}
    (hT : ∀ a, T a ≤ C * ((encPair encBits encBits a).length + 1) ^ d) :
    ∃ C' k, ∀ w y, y.length = ℓ w → T (w, y) ≤ C' * 2 ^ (k * w.length) := by
  refine ⟨C * 2 ^ (d * (B + 3)), d * (B + 3), fun w y hy => ?_⟩
  have hX : (encPair encBits encBits (w, y)).length + 1 ≤ 2 ^ ((B + 3) * (w.length + 1)) := by
    rw [length_encPair]
    simp only [encBits_apply]
    have h1 : w.length + 1 ≤ 2 ^ w.length := Nat.lt_two_pow_self
    have h2 : 2 ^ w.length ≤ 2 ^ (B * (w.length + 1) + w.length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (B * (w.length + 1)) ≤ 2 ^ (B * (w.length + 1) + w.length) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h4 : 2 ^ (B * (w.length + 1) + w.length + 2) ≤ 2 ^ ((B + 3) * (w.length + 1)) :=
      Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have h5 : 2 ^ (B * (w.length + 1) + w.length + 2) =
        4 * 2 ^ (B * (w.length + 1) + w.length) := by
      rw [pow_add]
      ring
    have := hℓ w
    omega
  calc T (w, y) ≤ C * (2 ^ ((B + 3) * (w.length + 1))) ^ d :=
        (hT _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX d))
    _ = C * 2 ^ (d * (B + 3)) * 2 ^ (d * (B + 3) * w.length) := by
        rw [← pow_mul, mul_assoc C, ← pow_add]
        congr 2
        ring

/-- **Polynomial-size witness circuits for succinct formulas from `NEXP ⊆ P/poly`**, a
consequence of the easy-witness lemma (`easyWitness_of_NEXP_subset_PPoly`): if `NEXP ⊆ P/poly`,
then for every polynomial-time succinct 3-CNF reduction `R` of a problem `H` there is a `c` such
that the formula of every `x ∈ H` is satisfied by the assignment, with variables read in binary, of
a De Morgan circuit with at most `c * (|x| + 1) ^ c` gates. This is the easy-witness lemma for the
verifier of the satisfying truth tables of the formulas
(`CookLevin.Quasilinear.PolySuccinctReduction.tableVerifier`), on instances `x` padded to length
`(|x| + 1) ^ (D + 1)`, where `(|x| + 1) ^ D` bounds the number of input bits of the tables. -/
theorem succinctWitness_of_NEXP_subset_PPoly
    (hN : ∀ L : Language Bool, (L : Set (List Bool)) ∈ NEXP encBits → L ∈ PPoly)
    {H : Set (List Bool)} (R : CookLevin.Quasilinear.PolySuccinctReduction H) :
    ∃ c : ℕ, ∀ x ∈ H, ∃ C : Circuit signature (R.variableBits x) 1,
      C.size ≤ c * (x.length + 1) ^ c ∧
      (R.formula x).eval (fun v => C.eval interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = true := by
  obtain ⟨D, A, hA⟩ := R.exists_degree_tableBits
  have hok := computableInPolyTime_isPadded (D + 1)
  -- the verifier of the padded formulas is a verifier for `NE`
  have hlen : ∀ w, R.tableLen (isPadded (D + 1)) w + 1 ≤ 2 ^ ((A + 1) * (w.length + 1)) := by
    intro w
    by_cases hw : isPadded (D + 1) w = true
    · have hz : (dropFrame w).length = ((unframe w).length + 1) ^ (D + 1) := of_decide_eq_true hw
      have hlw := length_unframe_add_dropFrame_le w
      have hb : R.tableBits (unframe w) ≤ A * (w.length + 1) := by
        refine (hA _).trans (Nat.mul_le_mul_left _ ?_)
        calc ((unframe w).length + 1) ^ D ≤ ((unframe w).length + 1) ^ (D + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.le_succ D)
          _ ≤ w.length + 1 := by omega
      simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hw, ↓reduceIte]
      have h1 := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hb
      have h2 : 1 ≤ 2 ^ (A * (w.length + 1)) := Nat.one_le_two_pow
      calc 2 ^ R.tableBits (unframe w) + 1 ≤ 2 ^ (A * (w.length + 1)) * 2 := by omega
        _ = 2 ^ (A * (w.length + 1) + 1) := (pow_succ _ _).symm
        _ ≤ 2 ^ ((A + 1) * (w.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    · simp only [CookLevin.Quasilinear.PolySuccinctReduction.tableLen, hw, Bool.false_eq_true,
        ↓reduceIte]
      exact Nat.one_le_two_pow
  obtain ⟨T, S, hTp, -, hO⟩ := (R.computableInPolyTime_tableVerifier hok).exists_computableInO
  obtain ⟨CT, dT, hTle⟩ := hTp.exists_le
  obtain ⟨c, hc⟩ := easyWitness_of_NEXP_subset_PPoly hN
    ⟨R.tableLen (isPadded (D + 1)), R.tableVerifier (isPadded (D + 1)), T, S,
      R.computableInPolyTime_tableLen hok, hO, ⟨A + 1, hlen⟩,
      exists_time_le_of_polyTime hlen hTle⟩
  refine ⟨max (c * 3 ^ c + 2) ((D + 1) * c), fun x hx => ?_⟩
  -- the padded instance `w = frame x ++ false ^ ((|x| + 1) ^ (D + 1))`
  obtain ⟨w, hw⟩ : ∃ w, w = frame x ++ List.replicate ((x.length + 1) ^ (D + 1)) false :=
    ⟨_, rfl⟩
  have hw1 : unframe w = x := by rw [hw, unframe_frame_append]
  have hok' : isPadded (D + 1) w = true := by
    refine decide_eq_true ?_
    rw [hw, dropFrame_frame_append, unframe_frame_append, List.length_replicate]
  have hlenw : w.length + 1 ≤ 3 * (x.length + 1) ^ (D + 1) := by
    rw [hw, List.length_append, length_frame, List.length_replicate]
    have : x.length + 1 ≤ (x.length + 1) ^ (D + 1) := Nat.le_self_pow (by omega) _
    omega
  subst hw1
  obtain ⟨T₁, hT₁, hTV₁⟩ := R.exists_tableVerifier_eq_true hok' hx
  obtain ⟨f, hfc, hfV⟩ := hc w T₁ hT₁ hTV₁
  obtain ⟨C, hCs, hCsat⟩ := R.exists_circuit_of_tableVerifier hok' hfV
  refine ⟨C, hCs.trans ?_, hCsat⟩
  -- its size
  set m := (unframe w).length
  have h1 : (w.length + 1) ^ c ≤ 3 ^ c * (m + 1) ^ ((D + 1) * c) := by
    rw [pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hlenw c
  have h2 : 1 ≤ (m + 1) ^ ((D + 1) * c) := Nat.one_le_pow _ _ (by omega)
  calc complexity interpretation (single f) + 2 ≤ c * (w.length + 1) ^ c + 2 :=
        Nat.add_le_add_right hfc 2
    _ ≤ c * (3 ^ c * (m + 1) ^ ((D + 1) * c)) + 2 * (m + 1) ^ ((D + 1) * c) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h1) (by omega)
    _ = (c * 3 ^ c + 2) * (m + 1) ^ ((D + 1) * c) := by ring
    _ ≤ max (c * 3 ^ c + 2) ((D + 1) * c) * (m + 1) ^ max (c * 3 ^ c + 2) ((D + 1) * c) :=
        Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))

end Cslib.Complexity.EasyWitness
