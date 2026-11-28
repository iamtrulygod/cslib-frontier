/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.CheckedDecoders
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.PolyWitness
public import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.Reduction
import CslibFrontier.Computability.Circuit.Boolean.ACC0.CodeLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Foundations.Data.Nat.NthRootGrowth
import Mathlib.Tactic.GCongr

/-!
# `E ^ NP ⊄ ACC⁰`

The polynomial-size case of Williams's lower bound for `E ^ NP` ([Williams2014], Theorem 1.2,
Section 5): `E ^ NP` is not contained in `ACC⁰`. Williams's Theorem 1.2 is stronger in size: for
every depth `d` and modulus `m` there are an `ε > 0` and a language in `E ^ NP` with no depth-`d`
circuits of size `2 ^ n ^ ε` with `MOD_m` gates. Here the size is polynomial, and a single
language has no such circuits of any depth or modulus. The proof is assembled from:

* the quasilinear succinct reduction of `NTIME (2 ^ n)` to 3-SAT with a polynomial-time clause
  function (`Cslib.Complexity.CookLevin.Quasilinear.exists_polySuccinctReduction`,
  [Williams2014], Fact 3.1);
* its compression into checked `AC⁰[m]` decoders under `P ⊆ ACC⁰`
  (`Cslib.Circuits.Boolean.SymAnd.exists_checkedDecoders`, [Williams2014], Lemma 3.1);
* the hard-witness theorem for checked decoders, from Williams's `ACC⁰-SAT` algorithm and the
  nondeterministic time hierarchy (`Cslib.Circuits.Boolean.SymAnd.exists_hard_checkedACC0Witness`,
  [Williams2014], Theorems 3.2 and 4.1);
* the witness language of the reduction, which is in `E ^ NP`
  (`Cslib.Complexity.CookLevin.Quasilinear.PolySuccinctReduction.witnessLanguage_mem_ENP`).

If `E ^ NP ⊆ ACC⁰`, then `P ⊆ ACC⁰` gives a depth `d` and modulus `m` for all of `P/poly`
(`exists_uniform_depth_ACC0_of_P_subset_ACC0`). The decoders of the reduction of the hard
language `H` are then checked `AC⁰[m]` circuits, and the witness language has small `AC⁰[m]`
circuits, which compute satisfying assignments of the formulas of all `x ∈ H`, contradicting the
hard-witness theorem at a large length.

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.clauseOutputBits`: the bits of a clause in the layout of the
  decoders.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.relabel_clauseExt`: a decoder computing the bits of a clause
  decodes that clause.
* `Cslib.Circuits.Boolean.SymAnd.exists_hard_formula`: if `P/poly` has `AC⁰[m]` circuits of depth
  `d`, some language in `NTIME (2 ^ n)` has a succinct reduction whose formulas at hard instances
  have no satisfying assignment computed by small `AC⁰[m]` circuits of depth `d + 1`.
* `Cslib.Circuits.Boolean.SymAnd.exists_hard_formula_deMorgan`: the same for satisfying
  assignments computed by De Morgan circuits of size `c * 2 ^ Nat.nthRoot r |x|`, if `P ⊆ ACC⁰`.
* `Cslib.Circuits.Boolean.SymAnd.not_forall_ENP_mem_ACC0`: `E ^ NP ⊄ ACC⁰`.

## References

* [R. Williams, *Non-Uniform ACC Circuit Lower Bounds*, July 31, 2012 version, Fact 3.1,
  Lemma 3.1, Theorems 1.2, 3.2 and 4.1][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInPolyTime
  Cslib.Circuits
  Cslib.Circuits.Boolean Cslib.Complexity Cslib.Logic.PL Filter

/-! ### The bits of a clause -/

/-- The bits of a clause for variables of `r` bits: for each literal, its variable in binary of
width `r`, most significant bit first, then its sign. -/
@[expose] def clauseOutputBits (r : ℕ) (c : Clause ℕ) : List Bool :=
  c.flatMap fun l => Cslib.BitString.binaryWord r l.1 ++ [l.2]

/-- The bits of a clause are polynomial-time from the width in unary and the clause. -/
theorem computableInPolyTime_clauseOutputBits {α : Type} {enc : α ↪ List Bool} {r : α → ℕ}
    {c : α → Clause ℕ} (hr : ComputableInPolyTime r enc encUnary)
    (hc : ComputableInPolyTime c enc (encList (encPair encNat encBool))) :
    ComputableInPolyTime (fun z => clauseOutputBits (r z) (c z)) enc encBits := by
  unfold clauseOutputBits
  have hbody : ComputableInPolyTime
      (fun q : α × (ℕ × Bool) => Cslib.BitString.binaryWord (r q.1) q.2.1 ++ [q.2.2])
      (encPair enc (encPair encNat encBool)) (encList encBool) := by
    have hw := Cslib.Complexity.binaryWord_polyTime (hr.comp (fst _ _))
      ((fst encNat encBool).comp (snd _ _))
    exact listAppend' (ComputableInPolyTime.bitsToList.comp hw)
      (cons' ((snd encNat encBool).comp (snd _ _)) (const []))
  exact ComputableInPolyTime.listToBits.comp (flatMapWithInput hc hbody)

/-- Reading past a block of length `n`. -/
private theorem getD_append_block {B rest : List Bool} {n : ℕ} (hB : B.length = n) (p : ℕ) :
    (B ++ rest).getD (n + p) false = rest.getD p false := by
  rw [List.getD_append_right _ _ _ _ (by omega), hB, Nat.add_sub_cancel_left]

/-- The bits at a position of the blocks of a three-literal clause. -/
private theorem getD_clauseOutputBits {r : ℕ} {c : Clause ℕ} (hc : c.length = 3)
    (hcr : ∀ l ∈ c, l.1 < 2 ^ r) (j : Fin 3) (i : ℕ) (hi : i ≤ r) :
    (clauseOutputBits r c).getD (j * (r + 1) + i) false =
      (Cslib.BitString.binaryWord r (c[(j : ℕ)]'(by omega)).1 ++
        [(c[(j : ℕ)]'(by omega)).2]).getD i false := by
  match c, hc with
  | [l₀, l₁, l₂], _ =>
    have hB : ∀ l ∈ [l₀, l₁, l₂],
        (Cslib.BitString.binaryWord r l.1 ++ [l.2]).length = r + 1 := fun l hl => by
      rw [List.length_append, Cslib.BitString.length_binaryWord (hcr l hl)]
      rfl
    have h₀ := hB l₀ (by simp)
    have h₁ := hB l₁ (by simp)
    have h₂ := hB l₂ (by simp)
    simp only [clauseOutputBits, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    fin_cases j
    · change ((Cslib.BitString.binaryWord r l₀.1 ++ [l₀.2]) ++
          ((Cslib.BitString.binaryWord r l₁.1 ++ [l₁.2]) ++
            (Cslib.BitString.binaryWord r l₂.1 ++ [l₂.2]))).getD (0 * (r + 1) + i) false =
          (Cslib.BitString.binaryWord r l₀.1 ++ [l₀.2]).getD i false
      rw [Nat.zero_mul, Nat.zero_add]
      exact List.getD_append _ _ _ _ (by omega)
    · change ((Cslib.BitString.binaryWord r l₀.1 ++ [l₀.2]) ++
          ((Cslib.BitString.binaryWord r l₁.1 ++ [l₁.2]) ++
            (Cslib.BitString.binaryWord r l₂.1 ++ [l₂.2]))).getD (1 * (r + 1) + i) false =
          (Cslib.BitString.binaryWord r l₁.1 ++ [l₁.2]).getD i false
      rw [Nat.one_mul, getD_append_block h₀]
      exact List.getD_append _ _ _ _ (by omega)
    · change ((Cslib.BitString.binaryWord r l₀.1 ++ [l₀.2]) ++
          ((Cslib.BitString.binaryWord r l₁.1 ++ [l₁.2]) ++
            (Cslib.BitString.binaryWord r l₂.1 ++ [l₂.2]))).getD (2 * (r + 1) + i) false =
          (Cslib.BitString.binaryWord r l₂.1 ++ [l₂.2]).getD i false
      rw [show 2 * (r + 1) + i = (r + 1) + ((r + 1) + i) by omega, getD_append_block h₀,
        getD_append_block h₁]

/-- **A decoder computing the bits of a clause decodes that clause**: if the outputs of `D` at
`b` are the bits of a three-literal clause `c` over variables below `2 ^ r`, the clause it
decodes at `b`, with variables numbered in binary, is `c`. -/
theorem relabel_clauseExt (m : ℕ) {q r : ℕ} (D : Circuit Unbounded.extSignature q (3 * (r + 1)))
    {c : Clause ℕ} (hc : c.length = 3) (hcr : ∀ l ∈ c, l.1 < 2 ^ r) (b : BitString q)
    (hD : ∀ w : Fin (3 * (r + 1)),
      D.eval (Unbounded.extInterpretation (modGate m)) b w = (clauseOutputBits r c).getD w false) :
    (clauseExt m D b).relabel variableIndex = c := by
  refine List.ext_getElem (by simp [clauseExt, hc]) fun j h₁ h₂ => ?_
  have hj : j < 3 := by simpa [clauseExt] using h₁
  have hl := hcr _ (List.getElem_mem h₂)
  have hlen := Cslib.BitString.length_binaryWord hl
  simp only [Clause.relabel, List.getElem_map, clauseExt, List.getElem_ofFn, Prod.map]
  refine Prod.ext ?_ ?_
  · simp only [variableIndex]
    have hbits : (List.ofFn fun i : Fin r => D.eval (Unbounded.extInterpretation (modGate m)) b
        (SuccinctVerifier.addressWire r ⟨j, hj⟩ i)) =
        Cslib.BitString.binaryWord r c[j].1 := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_ofFn, hD, SuccinctVerifier.addressWire]
      dsimp only
      rw [getD_clauseOutputBits hc hcr ⟨j, hj⟩ i (by simp at hi₁; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < _),
        List.getElem?_eq_getElem hi₂]
    rw [hbits, Cslib.BitString.binaryValue_binaryWord]
  · simp only [id]
    rw [hD, SuccinctVerifier.signWire]
    dsimp only
    rw [getD_clauseOutputBits hc hcr ⟨j, hj⟩ r le_rfl]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen.le, hlen, Nat.sub_self]
    rfl

/-! ### The lower bound -/

/-- Reading a variable in binary and back. -/
private theorem binaryWord_variableIndex {r : ℕ} (y : BitString r) :
    BitString.ofList r (Cslib.BitString.binaryWord r (variableIndex y)) =
      y := by
  have hlt : variableIndex y < 2 ^ r := by
    have := Cslib.BitString.binaryValue_lt_two_pow (List.ofFn y)
    simpa [variableIndex] using this
  have heq : Cslib.BitString.binaryWord r (variableIndex y) =
      List.ofFn y :=
    Cslib.BitString.binaryValue_injective_of_length_eq
      (by rw [Cslib.BitString.length_binaryWord hlt, List.length_ofFn])
      (by rw [Cslib.BitString.binaryValue_binaryWord]; rfl)
  rw [heq, BitString.ofList_ofFn]

/-- **A hard language with hard formulas** ([Williams2014], proof of Theorems 1.1 and 1.2): if
every language in `P/poly` has polynomial-size `AC⁰[m]` circuits of depth `d`, then some `H` in
`NTIME (2 ^ n)` has a quasilinear succinct reduction `R` whose formulas, at instances `x ∈ H` of
every large length, are satisfied by no assignment computed by an `AC⁰[m]` circuit of depth `d + 1`
and code length at most `2 ^ Nat.nthRoot r_w |x|`, with variables read in binary. -/
theorem exists_hard_formula {d m : ℕ} (hm : 2 ≤ m)
    (huniform : ∀ L ∈ PPoly, ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n,
      ∃ C : Circuit Unbounded.extSignature n 1,
        C.Computes (Unbounded.extInterpretation (modGate m)) (single (L.slice n)) ∧
        C.depth ≤ d ∧ C.size ≤ s n) :
    ∃ (r_w : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r_w ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ W : Circuit Unbounded.extSignature (R.variableBits x) 1, W.depth ≤ d + 1 →
          (Circuit.encCode Unbounded.encExtOp W.code).length ≤ 2 ^ Nat.nthRoot r_w x.length →
          (R.formula x).eval (fun v => W.eval (Unbounded.extInterpretation (modGate m))
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  obtain ⟨r_w, H, hrw, hH, hhard⟩ :=
    exists_hard_checkedACC0Witness (d + 5) (d + 2) (d + 1) (show 0 < m by omega)
  obtain ⟨R⟩ := CookLevin.Quasilinear.exists_polySuccinctReduction hH
  -- the bits of the clauses, and their checked decoders
  have hJ : ComputableInPolyTime (fun x => 3 * (R.variableBits x + 1)) encBits encUnary := by
    have := R.variableBits_polyTime
    fun_prop
  have hF : ComputableInPolyTime
      (fun p : List Bool × List Bool =>
        clauseOutputBits (R.variableBits p.1) (R.clause (p.1, Cslib.BitString.binaryValue p.2)))
      (encPair encBits encBits) encBits :=
    computableInPolyTime_clauseOutputBits (R.variableBits_polyTime.comp (fst _ _))
      (R.clause_polyTime.comp ((fst _ _).prod
        (ComputableInPolyTime.bitsBinaryValue.comp (snd _ _))))
  obtain ⟨D, hsound, hcomp⟩ :=
    exists_checkedDecoders (show 0 < m by omega) huniform R.addressBits_polyTime hJ hF
  have hrel (x e : List Bool)
      (h : ⟨R.addressBits x, D.check (x, e)⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)))
      (b : BitString (R.addressBits x)) :
      (clauseExt m (D.decoder (x, e)) b).relabel variableIndex =
        R.clause (x, Cslib.BitString.binaryValue (List.ofFn b)) :=
    relabel_clauseExt m (D.decoder (x, e)) (R.length_clause _ _) (R.clause_lt _ _) b
      fun w => hsound x e h b w
  -- the hard instance
  have hsoundH : ∀ x e, e.length = D.certLength x →
      ⟨R.addressBits x, D.check (x, e)⟩ ∉
        SignatureCircuitSAT (Unbounded.extInterpretation (modGate m)) →
      (toCNFExt m (D.decoder (x, e))).Satisfiable → x ∈ H := by
    rintro x e - hunsat ⟨τ, hτ⟩
    refine (R.mem_iff x).2 ⟨fun v => τ (BitString.ofList _
      (Cslib.BitString.binaryWord (R.variableBits x) v)), ?_⟩
    rw [CNF.eval_map_eq_true_iff]
    intro i hi
    rw [List.mem_range] at hi
    set b : BitString (R.addressBits x) :=
      BitString.ofList _ (Cslib.BitString.binaryWord (R.addressBits x) i)
    have hb : Cslib.BitString.binaryValue (List.ofFn b) = i := by
      rw [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hi),
        Cslib.BitString.binaryValue_binaryWord]
    have hclause := (eval_toCNFExt_eq_true_iff m _ τ).1 hτ b
    rw [← hb, ← hrel x e hunsat b, Clause.eval_relabel]
    convert hclause using 2
    funext y
    simp only [Function.comp_apply, binaryWord_variableIndex]
  refine ⟨r_w, H, R, hrw, hH, fun N₀ => ?_⟩
  obtain ⟨x, hxH, hx, hnoW⟩ := hhard D (5 + R.slack)
    R.addressBits_polyTime R.addressBits_polyTime R.variableBits_polyTime
    R.addressBits_le_mul R.addressBits_le_mul hsoundH N₀
  obtain ⟨e, he, hunsat⟩ := hcomp x
  refine ⟨x, hxH, hx, fun W hWd hWl => ?_⟩
  rw [← Bool.not_eq_true]
  intro hsat
  refine hnoW ⟨e, he, hunsat, W, hWd, hWl, ?_⟩
  rw [eval_toCNFExt_eq_true_iff]
  intro b
  have hWb : (fun y => W.eval (Unbounded.extInterpretation (modGate m)) y 0) =
      (fun v => W.eval (Unbounded.extInterpretation (modGate m))
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) ∘
        variableIndex := by
    funext y
    simp only [Function.comp_apply, binaryWord_variableIndex]
  rw [hWb, ← Clause.eval_relabel, hrel x e hunsat b]
  rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, CNF.eval_map_eq_true_iff] at hsat
  refine hsat _ (List.mem_range.2 ?_)
  have := Cslib.BitString.binaryValue_lt_two_pow (List.ofFn b)
  simpa using this

/-- **A hard language with hard formulas for De Morgan witnesses** ([Williams2014], proof of
Theorems 1.1 and 1.2): if `P ⊆ ACC⁰`, then for some `r > 0` there is a language `H` in
`NTIME (2 ^ n)` with a quasilinear succinct reduction `R` such that, for every `c` and every
length bound, some instance `x ∈ H` of at least that length has a formula that no De Morgan circuit
of size at most `c * 2 ^ Nat.nthRoot r |x|` satisfies, with variables read in binary. This is
`exists_hard_formula` for the satisfying assignments computed by small De Morgan circuits, which
the `AC⁰[m]` circuits for circuit evaluation turn into small `AC⁰[m]` circuits of depth `d + 1`
(`Unbounded.exists_computes_code_le`); it is used with an easy-witness lemma for `NEXP` or
`NQuasiP`. -/
theorem exists_hard_formula_deMorgan
    (hP : ∀ L : Language Bool, (L : Set (List Bool)) ∈ P encBits → L ∈ ACC0) :
    ∃ (r : ℕ) (H : Set (List Bool)) (R : CookLevin.Quasilinear.PolySuccinctReduction H),
      0 < r ∧ H ∈ NTIME encBits (fun n => 2 ^ n) ∧ ∀ c N₀ : ℕ, ∃ x ∈ H, N₀ ≤ x.length ∧
        ∀ C : Circuit signature (R.variableBits x) 1,
          C.size ≤ c * 2 ^ Nat.nthRoot r x.length →
          (R.formula x).eval (fun v => C.eval interpretation
            (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) = false := by
  obtain ⟨d, m, hm, huniform⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 hP
  obtain ⟨r_w, H, R, hrw, hH, hhard⟩ := exists_hard_formula hm huniform
  refine ⟨2 * r_w, H, R, by omega, hH, fun c N₀ => ?_⟩
  -- `AC⁰[m]` circuits for circuit evaluation, and the code length of the witnesses
  obtain ⟨sE, hsE, hU⟩ := huniform circuitEvalLanguage
    (ACC0_subset_PPoly (hP _ circuitEvalLanguage_mem_P))
  obtain ⟨c₀, k₀, hW⟩ := Unbounded.exists_computes_code_le (by omega : 0 < m) hsE hU
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  -- the code-length budget, as a polynomial in a bound `t` for the variable count and the size
  let B : ℕ → ℕ := fun t => c₀ * (t + t + 1) ^ k₀
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  obtain ⟨cB, kB, hB_le⟩ := polynomiallyBounded_iff_le.1 hB
  -- the bound `t = M n` is `2 ^ O (n ^ (1 / 2 r_w))` up to a polynomial
  let M : ℕ → ℕ := fun n => (cr + c) * (n + 1) ^ kr * 2 ^ Nat.nthRoot (2 * r_w) n
  have hBM : ∀ n, B (M n) ≤ cB * (cr + c + 1) ^ kB * (n + 1) ^ (kr * kB) *
      2 ^ (kB * Nat.nthRoot (2 * r_w) n) := fun n => by
    have h1 : 1 ≤ (n + 1) ^ kr * 2 ^ Nat.nthRoot (2 * r_w) n :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    have h2 : M n + 1 ≤ (cr + c + 1) * (n + 1) ^ kr * 2 ^ Nat.nthRoot (2 * r_w) n := by
      simp only [M]
      nlinarith
    calc B (M n) ≤ cB * (M n + 1) ^ kB := hB_le _
      _ ≤ cB * ((cr + c + 1) * (n + 1) ^ kr * 2 ^ Nat.nthRoot (2 * r_w) n) ^ kB :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)
      _ = _ := by
          generalize cr + c + 1 = A
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (Nat.nthRoot (2 * r_w) n) kB]
          ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    (Nat.eventually_mul_pow_mul_two_pow_le_two_pow_nthRoot hrw (cB * (cr + c + 1) ^ kB)
      (kr * kB) kB)
  obtain ⟨x, hxH, hx, hno⟩ := hhard (max N₀ N₁)
  refine ⟨x, hxH, (le_max_left _ _).trans hx, fun C hCs => ?_⟩
  obtain ⟨W, hWc, hWd, hWl⟩ := hW C
  have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
    have := hr_le x
    simpa [encUnary_apply] using this
  have hQ1 : 1 ≤ 2 ^ Nat.nthRoot (2 * r_w) x.length := Nat.one_le_two_pow
  have hX1 : 1 ≤ (x.length + 1) ^ kr := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hrM : R.variableBits x ≤ M x.length := by
    refine hr.trans ?_
    calc cr * (x.length + 1) ^ kr = cr * (x.length + 1) ^ kr * 1 := (mul_one _).symm
      _ ≤ (cr + c) * (x.length + 1) ^ kr * 2 ^ Nat.nthRoot (2 * r_w) x.length :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) hQ1
  have hSM : C.size ≤ M x.length := by
    refine hCs.trans ?_
    exact Nat.mul_le_mul_right _ (le_trans (by omega : c ≤ (cr + c) * 1)
      (Nat.mul_le_mul_left _ hX1))
  have hlen : (Circuit.encCode Unbounded.encExtOp W.code).length ≤
      2 ^ Nat.nthRoot r_w x.length :=
    calc (Circuit.encCode Unbounded.encExtOp W.code).length
        ≤ c₀ * (R.variableBits x + C.size + 1) ^ k₀ := hWl
      _ ≤ B (M x.length) := by dsimp only [B]; gcongr
      _ ≤ _ := hBM _
      _ ≤ 2 ^ Nat.nthRoot r_w x.length := hN₁ _ ((le_max_right _ _).trans hx)
  have hfalse := hno W hWd hlen
  have hEq : (fun v => W.eval (Unbounded.extInterpretation (modGate m))
      (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) =
      fun v => C.eval interpretation
        (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0 := by
    funext v
    exact congrFun (hWc _) 0
  rw [hEq] at hfalse
  exact hfalse

/-- **`E ^ NP ⊄ ACC⁰`** (the polynomial-size case of [Williams2014], Theorem 1.2): some language
in `E ^ NP` has no polynomial-size circuits of any constant depth over negation, unbounded fan-in
conjunction and disjunction, and `MOD_m` gates, for any modulus `m ≥ 2`. Williams's Theorem 1.2
is an exponential size-depth tradeoff: for every depth `d` and modulus `m` there are an `ε > 0`
and a language in `E ^ NP` with no depth-`d` circuits of size `2 ^ n ^ ε` with `MOD_m` gates.
This theorem has polynomial size instead, and one language for every depth and modulus.
If `E ^ NP ⊆ ACC⁰`, the witness language
of the reduction of `exists_hard_formula`, which is in `E ^ NP`, has small `AC⁰[m]` circuits, and
with the instance hardwired they compute a satisfying assignment of its formula. -/
theorem not_forall_ENP_mem_ACC0 :
    ¬ ∀ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits → L ∈ ACC0 := by
  intro hall
  obtain ⟨d, m, hm, huniform⟩ := exists_uniform_depth_ACC0_of_P_subset_ACC0 fun L hL =>
    hall L (E_subset_ENP encBits (P_subset_E hL))
  obtain ⟨r_w, H, R, hrw, -, hhard⟩ := exists_hard_formula hm huniform
  obtain ⟨cr, kr, hr_le⟩ := R.variableBits_polyTime.polyBounded_length.exists_le
  -- small circuits for the witness language, with `frame x` hardwired
  obtain ⟨s, hs, hW⟩ := huniform R.witnessLanguage
    (ACC0_subset_PPoly (hall _ R.witnessLanguage_mem_ENP))
  obtain ⟨c, k, hWc⟩ := Unbounded.exists_hardwirePrefix_code_le (by omega : 0 < m) hs hW
  let B : ℕ → ℕ := fun n => c * (2 * n + 1 + cr * (n + 1) ^ kr + 1) ^ k
  have hB : PolynomiallyBounded B := by dsimp only [B]; fun_prop
  obtain ⟨cB, kB, hB_le⟩ := polynomiallyBounded_iff_le.1 hB
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (Nat.eventually_mul_pow_le_two_pow_nthRoot hrw cB kB)
  obtain ⟨x, hxH, hx, hno⟩ := hhard N₀
  obtain ⟨W, hWe, hWd, hWl⟩ := hWc (frame x) (R.variableBits x)
  have hlen : (Circuit.encCode Unbounded.encExtOp W.code).length ≤
      2 ^ Nat.nthRoot r_w x.length := by
    have hr : R.variableBits x ≤ cr * (x.length + 1) ^ kr := by
      have := hr_le x
      simpa [encUnary_apply] using this
    calc (Circuit.encCode Unbounded.encExtOp W.code).length
        ≤ c * ((frame x).length + R.variableBits x + 1) ^ k := hWl
      _ ≤ B x.length := by dsimp only [B]; rw [length_frame]; gcongr
      _ ≤ cB * (x.length + 1) ^ kB := hB_le _
      _ ≤ 2 ^ Nat.nthRoot r_w x.length := hN₀ _ hx
  have hfalse := hno W hWd hlen
  have hsat := SAT.eval_witnessBit (R.formula_mem_SAT hxH)
  have hEq : (R.formula x).eval (fun v => W.eval (Unbounded.extInterpretation (modGate m))
      (BitString.ofList _ (Cslib.BitString.binaryWord (R.variableBits x) v)) 0) =
      (R.formula x).eval (fun v => SAT.witnessBit (R.formula x, v)) := by
    refine CNF.eval_congr fun v hv => ?_
    obtain ⟨c, hc, b, hvb⟩ := CNF.mem_vars.1 hv
    rw [CookLevin.Quasilinear.PolySuccinctReduction.formula, List.mem_map] at hc
    obtain ⟨i, -, rfl⟩ := hc
    have hlt := R.clause_lt x i _ hvb
    refine Bool.eq_iff_iff.2 ((hWe _).trans ((R.frame_append_mem_witnessLanguage_iff x _).trans ?_))
    rw [BitString.ofFn_ofList (Cslib.BitString.length_binaryWord hlt),
      Cslib.BitString.binaryValue_binaryWord]
  rw [hEq, hsat] at hfalse
  exact Bool.noConfusion hfalse

end Cslib.Circuits.Boolean.SymAnd
