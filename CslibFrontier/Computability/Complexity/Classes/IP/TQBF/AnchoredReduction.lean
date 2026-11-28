/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.ACC0.UniversalSimulation
public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF.AnchoredLanguage
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TQBF
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Problems.TQBF.Closed
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Downward self-reducibility and hardness of the anchored language

The anchored language `Cslib.Complexity.QBFProtocol.anchoredLanguage` is `PSPACE`-hard
(`Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard`) and downward self-reducible from
circuits (`Cslib.Complexity.QBFProtocol.exists_dsr_anchoredLanguage`). These are two of the
properties of the structured language of [MurrayWilliams2018], Theorem 2.2, that Theorem 3.1 uses
(the others are in the files that import this one): the circuits are De Morgan circuits
(`Cslib.Circuits.Boolean.signature`), and `PSPACE` membership, which Theorem 2.2 also states, is
not proved here.

* **Decoding and validity.** The word of an instance is read back by
  `Cslib.Complexity.QBFProtocol.rawDecoder` (`Cslib.Complexity.QBFProtocol.withInstance`), the
  instances have the unary encoding `Cslib.Complexity.QBFProtocol.encAnchoredUnary` for the
  computations, and the validity of an instance is decided in polynomial time
  (`Cslib.Complexity.QBFProtocol.validB`,
  `Cslib.Complexity.QBFProtocol.computableInPolyTime_validB`).
* **Downward self-reduction.** On `true :: y'`, evaluate the circuit on `y'`. On `false :: u`,
  decode `u` as a valid instance, find the blocks of the arguments of the node at the start of the
  block by `Cslib.Complexity.QBFProtocol.firstLen`, ask the circuit for every bit of the value of
  each argument, written at the padded length (`Cslib.Complexity.QBFProtocol.queryValue`),
  combine them by the arithmetization's recursion modulo `p`
  (`Cslib.Complexity.QBFProtocol.combineVal`) and answer the bit asked for
  (`Cslib.Complexity.QBFProtocol.dsrDecide`). Its correctness is
  `Cslib.Complexity.QBFProtocol.dsrDecide_iff`, from the equations of the values of
  `Cslib.Complexity.QBFProtocol.ValueInstance.value_not`, `.value_bin` and `.value_op`.
* **Hardness.** A closed formula `ψ` goes to the instance asking for bit `0` of the value of its
  arithmetization at the origin (`Cslib.Complexity.QBFProtocol.tqbfToAnchored`), which is `1` or
  `0` as `ψ` is true or false.

## Main results

* `Cslib.Complexity.QBFProtocol.computableInPolyTime_dsrDecide`,
  `Cslib.Complexity.QBFProtocol.dsrDecide_iff`,
  `Cslib.Complexity.QBFProtocol.exists_dsr_anchoredLanguage`: downward self-reducibility.
* `Cslib.Complexity.QBFProtocol.mem_TQBF_iff_tqbfToAnchored`,
  `Cslib.Complexity.QBFProtocol.anchoredLanguage_pspaceHard`: `PSPACE`-hardness.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018], Theorem 2.2
* [A. Shamir, *IP = PSPACE*][Shamir1992]
* [A. Shen, *IP = SPACE: simplified proof*][Shen1992]
-/

public section

namespace Cslib.Complexity.QBFProtocol

open Cslib.Logic.PL Turing.MultiTapeTM Machine

/-- A word padded with leading `true`s to length `k`. -/
@[expose] def padTo (k : ℕ) (w : List Bool) : List Bool := List.replicate (k - w.length) true ++ w

/-- The value, modulo the modulus, of the number whose bit `j` is the answer of the evaluator `ev`
on the circuit code `c` and the word of the instance asking for bit `j`, padded to length `k`:
Horner's rule from the top bit. -/
@[expose] def queryValue (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : ℕ :=
  ((List.range (modulus ψ)).reverse).foldl (fun acc j =>
    (2 * acc + (ev (c ++ padTo k (false :: encAnchored ⟨ψ, s, l, pt, j⟩))).toNat) %
      modulus ψ) 0

/-- The token at the start of a block of the tokens of the arithmetization. -/
@[expose] def headTok (ψ : QBF ℕ) (s : ℕ) : ArithQBF.Kind × ℕ :=
  (loopInput ψ).tokens.getD s (.top, 0)

/-- The length of the first argument of the node at the start of a block. -/
@[expose] def leftLen (ψ : QBF ℕ) (s : ℕ) : ℕ := firstLen ((loopInput ψ).tokens.drop (s + 1))

/-- The point with the variable `v` set to `z`. -/
@[expose] def setPt (xs pt : List ℕ) (v z : ℕ) : List ℕ :=
  (xs.zip pt).map fun q => if q.1 = v then z else q.2

/-- The value of the variable `v` at the point. -/
@[expose] def ptVal (xs pt : List ℕ) (v : ℕ) : ℕ := lookupPt (xs.zip pt) v

/-- The value of a node from its kind, the value of its variable, and the values of its arguments
(`c₁` of the argument of a negation, `cL` and `cR` of the arguments of a connective, `cA` and `cB`
of the body of an operator at `0` and `1`), modulo `m`. -/
@[expose] def combineVal (m : ℕ) (k : ArithQBF.Kind) (pv c₁ cL cR cA cB : ℕ) : ℕ :=
  match k with
  | .var => pv % m
  | .top => 1 % m
  | .bot => 0
  | .not => subMod m 1 c₁
  | .and => connectiveMod m .and cL cR
  | .or => connectiveMod m .or cL cR
  | .ex => operatorMod m .ex pv cA cB
  | .all => operatorMod m .all pv cA cB
  | .lin => operatorMod m .lin pv cA cB

/-- **The value of an anchored instance from the circuit's answers on its children.** -/
@[expose] def anchoredValue (ev : List Bool → Bool) (c : List Bool) (k : ℕ) (ψ : QBF ℕ) (s l : ℕ)
    (pt : List ℕ) : ℕ :=
  combineVal (modulus ψ) (headTok ψ s).1 (ptVal (loopInput ψ).xs pt (headTok ψ s).2)
    (queryValue ev c k ψ (s + 1) (l - 1) pt)
    (queryValue ev c k ψ (s + 1) (leftLen ψ s) pt)
    (queryValue ev c k ψ (s + 1 + leftLen ψ s) (l - 1 - leftLen ψ s) pt)
    (queryValue ev c k ψ (s + 1) (l - 1) (setPt (loopInput ψ).xs pt (headTok ψ s).2 0))
    (queryValue ev c k ψ (s + 1) (l - 1) (setPt (loopInput ψ).xs pt (headTok ψ s).2 1))

/-- The bit `b` of `v`, by halving `b` times. -/
@[expose] def bitAt (v b : ℕ) : Bool :=
  decide ((List.replicate b true).foldl (fun a _ => a / 2) v % 2 = 1)

/-- **The validity of an anchored instance as a Boolean.** -/
@[expose] def validB (I : AnchoredInstance) : Bool :=
  decide I.formula.Closed && decide (I.start < (loopInput I.formula).tokens.length) &&
    decide (firstLen ((loopInput I.formula).tokens.drop I.start) = I.len) &&
    decide (I.point.length = (loopInput I.formula).xs.length) &&
    I.point.all (fun v => decide (v < modulus I.formula)) && decide (I.bit < modulus I.formula)

/-- The validity Boolean decides validity. -/
theorem validB_iff {I : AnchoredInstance} : validB I = true ↔ I.Valid := by
  constructor
  · intro h
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    simp only [validB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩

/-- The decoder of formulas. -/
@[expose] noncomputable def qbfDecoder : PartialDecoder encQBF :=
  PartialDecoder.checked (fun w => some (Cslib.Complexity.TQBF.decodeQBF w))
    (fun φ => by rw [Cslib.Complexity.TQBF.decodeQBF_encQBF])
    ((ComputableInPolyTime.optionSome encQBF).comp Cslib.Complexity.TQBF.decodeQBF_pt)

/-- The decoder of the fields of an anchored instance. -/
@[expose] noncomputable def rawDecoder : PartialDecoder encRaw :=
  qbfDecoder.pair ((PartialDecoder.ofDecoder Decoder.bits).pair
    ((PartialDecoder.ofDecoder Decoder.unary).pair
      ((PartialDecoder.ofDecoder Decoder.bits).list.pair
        (PartialDecoder.ofDecoder Decoder.bits))))

/-- **The unary encoding of anchored instances**, for the computations on them: the formula, the
start, the length, the framed list of the point values and the bit, with the numbers in unary
(`encUnary`) and each framed by `encPair`. Unlike `encAnchored`, nothing is padded. -/
enc_structure encAnchoredUnary : AnchoredInstance where
  formula : encQBF, start : encUnary, len : encUnary, point : (encList encUnary), bit : encUnary

-- Encoded words unchanged: `encAnchoredUnary` is the encoding of the tuple of the fields that
-- the checker used before the structure was introduced.
private theorem encAnchoredUnary_eq_tuple (I : AnchoredInstance) :
    encAnchoredUnary I = encPair encQBF (encPair encUnary (encPair encUnary
      (encPair (encList encUnary) encUnary))) (I.formula, I.start, I.len, I.point, I.bit) :=
  rfl

/-- Apply `f` to the instance whose word is `u`, or give `d` when `u` is not the word of an
instance: the `true`s of the padded numbers of the decoded fields are counted. -/
@[expose] noncomputable def withInstance {δ : Type} (u : List Bool) (d : δ)
    (f : AnchoredInstance → δ) : δ :=
  (rawDecoder.decode u).elim d fun r => f r.toInstance

/-- The verdict on an instance, from the evaluator `ev` on the circuit code `c` and the word `u`
that was decoded: the word is that of the instance, the instance is valid, and the bit of its
value is set. -/
@[expose] def dsrOnInstance (ev : List Bool → Bool) (c u : List Bool) (I : AnchoredInstance) :
    Bool :=
  validB I && decide (encAnchored I = u) &&
    bitAt (anchoredValue ev c u.length I.formula I.start I.len I.point) I.bit

/-- The verdict on the word `u` of an instance. -/
@[expose] noncomputable def dsrStep (ev : List Bool → Bool) (c u : List Bool) : Bool :=
  withInstance u false (dsrOnInstance ev c u)

/-- **The downward self-reduction**: on a word `true :: y₁`, the evaluator on the circuit code
and `y₁`; on a word `false :: u`, the verdict on `u`. -/
@[expose] noncomputable def dsrDecideWith (ev : List Bool → Bool)
    (q : List Bool × List Bool) : Bool :=
  if q.2.headD false then ev (q.1 ++ q.2.tail) else dsrStep ev q.1 q.2.tail

section PolyTime

open ComputableInPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- The number of `true`s of a computed word. -/
@[fun_prop]
theorem computableInPolyTime_countTrue {w : γ → List Bool}
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => (w x).count true) encIn encUnary :=
  countWithInput (encA := encBool) ((bits_encList_polyTime encBool).1.comp hw)
    (const true (encOut := encBool))

/-- The instance of raw fields is computable in polynomial time. -/
theorem computableInPolyTime_toInstance :
    ComputableInPolyTime RawInstance.toInstance encRaw encAnchoredUnary := by
  have hr2 := snd encQBF (encPair encBits (encPair encUnary (encPair (encList encBits) encBits)))
  have hr3 := (snd encBits (encPair encUnary (encPair (encList encBits) encBits))).comp hr2
  have hr4 := (snd encUnary (encPair (encList encBits) encBits)).comp hr3
  have hs : ComputableInPolyTime (fun r : RawInstance => r.start.count true) encRaw encUnary :=
    computableInPolyTime_countTrue ((fst encBits _).comp hr2)
  have hl : ComputableInPolyTime (fun r : RawInstance => r.len) encRaw encUnary :=
    (fst encUnary _).comp hr3
  have hpt : ComputableInPolyTime (fun r : RawInstance => r.point.map (List.count true)) encRaw
      (encList encUnary) :=
    mapWithInput (f := fun _ w => w.count true) ((fst (encList encBits) encBits).comp hr4)
      (computableInPolyTime_countTrue (snd encRaw encBits))
  have hb : ComputableInPolyTime (fun r : RawInstance => r.bit.count true) encRaw encUnary :=
    computableInPolyTime_countTrue ((snd (encList encBits) encBits).comp hr4)
  exact encAnchoredUnary_mk_polyTime (fst encQBF _) hs hl hpt hb

/-- **Reading the instance of a word is polynomial-time.** -/
theorem computableInPolyTime_withInstance {δ : Type} {encOut : δ ↪ List Bool} {u : γ → List Bool}
    {d : γ → δ} {f : γ → AnchoredInstance → δ} (hu : ComputableInPolyTime u encIn encBits)
    (hd : ComputableInPolyTime d encIn encOut)
    (hf : ComputableInPolyTime (fun p : γ × AnchoredInstance => f p.1 p.2)
      (encPair encIn encAnchoredUnary) encOut) :
    ComputableInPolyTime (fun x => withInstance (u x) (d x) (f x)) encIn encOut := by
  unfold withInstance
  have hdec : ComputableInPolyTime (fun x => rawDecoder.decode (u x)) encIn
      (encOption encRaw) := rawDecoder.computable.comp hu
  refine optionElimWithInput (body := fun a r => f a r.toInstance) hdec hd ?_
  exact hf.comp
    ((fst encIn encRaw).prod (computableInPolyTime_toInstance.comp (snd encIn encRaw)))

/-- The bits of `n` copies of a bit. -/
private theorem computableInPolyTime_replicateBits {n : γ → ℕ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (b : Bool) : ComputableInPolyTime (fun x => List.replicate (n x) b) encIn encBits :=
  (bits_encList_polyTime encBool).2.comp (replicate hn (const b (encOut := encBool)))

/-- A padded number is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padUnary {m v : γ → ℕ} (hm : ComputableInPolyTime m encIn encUnary)
    (hv : ComputableInPolyTime v encIn encUnary) :
    ComputableInPolyTime (fun x => padUnary (m x) (v x)) encIn encBits := by
  unfold padUnary
  exact bitsAppend (computableInPolyTime_replicateBits hv true)
    (computableInPolyTime_replicateBits (unary_sub' hm hv) false)

/-- A word padded to a length is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_padTo {k : γ → ℕ} {w : γ → List Bool}
    (hk : ComputableInPolyTime k encIn encUnary) (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun x => padTo (k x) (w x)) encIn encBits := by
  unfold padTo
  exact bitsAppend (computableInPolyTime_replicateBits (unary_sub' hk (length_bits_comp hw)) true)
    hw

/-- The word of an anchored instance is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_encAnchored {I : γ → AnchoredInstance}
    (hI : ComputableInPolyTime I encIn encAnchoredUnary) :
    ComputableInPolyTime (fun x => encAnchored (I x)) encIn encBits := by
  have hψ : ComputableInPolyTime (fun x => (I x).formula) encIn encQBF := by fun_prop
  have hs : ComputableInPolyTime (fun x => (I x).start) encIn encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun x => (I x).len) encIn encUnary := by fun_prop
  have hpt : ComputableInPolyTime (fun x => (I x).point) encIn (encList encUnary) := by fun_prop
  have hb : ComputableInPolyTime (fun x => (I x).bit) encIn encUnary := by fun_prop
  have hT : ComputableInPolyTime (fun x => (loopInput (I x).formula).tokens.length) encIn
      encUnary := by fun_prop
  have hm : ComputableInPolyTime (fun x => modulus (I x).formula) encIn encUnary := by fun_prop
  have hps : ComputableInPolyTime
      (fun x => padUnary (loopInput (I x).formula).tokens.length (I x).start) encIn encBits := by
    fun_prop
  have hpts : ComputableInPolyTime (fun x => (I x).point.map (padUnary (modulus (I x).formula)))
      encIn (encList encBits) :=
    mapWithInput (f := fun x v => padUnary (modulus (I x).formula) v) hpt (by fun_prop)
  have hpb : ComputableInPolyTime (fun x => padUnary (modulus (I x).formula) (I x).bit) encIn
      encBits := by fun_prop
  have h : ComputableInPolyTime (fun x => encRaw (I x).rawOf) encIn encBits :=
    encoding_comp (hψ.prod (hps.prod (hl.prod (hpts.prod hpb))))
  exact h

/-- The step of the computation of `queryValue` is computable in polynomial time. -/
private theorem computableInPolyTime_queryStep {δ : Type} {encD : δ ↪ List Bool}
    {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : δ → List Bool} {k s l j acc : δ → ℕ}
    {ψ : δ → QBF ℕ} {pt : δ → List ℕ} (hc : ComputableInPolyTime c encD encBits)
    (hk : ComputableInPolyTime k encD encUnary) (hψ : ComputableInPolyTime ψ encD encQBF)
    (hs : ComputableInPolyTime s encD encUnary) (hl : ComputableInPolyTime l encD encUnary)
    (hpt : ComputableInPolyTime pt encD (encList encUnary))
    (hj : ComputableInPolyTime j encD encUnary) (hacc : ComputableInPolyTime acc encD encUnary) :
    ComputableInPolyTime (fun d => (2 * acc d + (ev (c d ++ padTo (k d)
      (false :: encAnchored ⟨ψ d, s d, l d, pt d, j d⟩))).toNat) % modulus (ψ d)) encD
      encUnary := by
  have hq := computableInPolyTime_encAnchored (encAnchoredUnary_mk_polyTime hψ hs hl hpt hj)
  have hw : ComputableInPolyTime (fun d => c d ++ padTo (k d)
      (false :: encAnchored ⟨ψ d, s d, l d, pt d, j d⟩)) encD encBits :=
    bitsAppend hc (computableInPolyTime_padTo hk (bitsCons (const false) hq))
  have he := bool_toUnary.comp (hev.comp hw)
  exact unary_mod' (unary_add' (unary_mul' (const 2) hacc) he) (computableInPolyTime_modulus hψ)

/-- **The value from the answers on the children is computable in polynomial time**, given a
polynomial-time evaluator. -/
@[fun_prop]
theorem computableInPolyTime_queryValue {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : γ → List Bool} {k s l : γ → ℕ}
    {ψ : γ → QBF ℕ} {pt : γ → List ℕ} (hc : ComputableInPolyTime c encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => queryValue ev (c x) (k x) (ψ x) (s x) (l x) (pt x)) encIn
      encUnary := by
  have hm : ComputableInPolyTime (fun x => modulus (ψ x)) encIn encUnary :=
    computableInPolyTime_modulus hψ
  unfold queryValue
  have hx : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.1)
      (encPair (encPair encIn encUnary) encUnary) encIn :=
    (fst encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
  have hacc : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.1.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    (snd encIn encUnary).comp (fst (encPair encIn encUnary) encUnary)
  have hj : ComputableInPolyTime (fun p : (γ × ℕ) × ℕ => p.2)
      (encPair (encPair encIn encUnary) encUnary) encUnary :=
    snd (encPair encIn encUnary) encUnary
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (list := fun x => (List.range (modulus (ψ x))).reverse) (init := fun _ => 0)
    (step := fun x acc j => (2 * acc + (ev (c x ++ padTo (k x)
      (false :: encAnchored ⟨ψ x, s x, l x, pt x, j⟩))).toNat) % modulus (ψ x))
    (const 0) ⟨?_, ?_, inferInstance, inferInstance⟩
    (growth := fun x => modulus (ψ x)) ⟨polyBounded hm, fun x acc j _ => ?_⟩
  · exact (listReverse encUnary).comp (range.comp hm)
  · exact computableInPolyTime_queryStep hev (hc.comp hx) (hk.comp hx) (hψ.comp hx) (hs.comp hx)
      (hl.comp hx) (hpt.comp hx) hj hacc
  · simp only [encUnary_apply, List.length_replicate]
    have := Nat.mod_lt (2 * acc + (ev (c x ++ padTo (k x)
      (false :: encAnchored ⟨ψ x, s x, l x, pt x, j⟩))).toNat) (prime_modulus (ψ x)).1.pos
    omega

/-- The token at the start of a block is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_headTok {ψ : γ → QBF ℕ} {s : γ → ℕ}
    (hψ : ComputableInPolyTime ψ encIn encQBF) (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => headTok (ψ x) (s x)) encIn encArithToken := by
  unfold headTok
  have h : ComputableInPolyTime (fun x => (loopInput (ψ x)).tokens) encIn
      (encList encArithToken) := by fun_prop
  exact listGetDWithInput h hs _

/-- The length of the first argument at the start of a block is computable in polynomial
time. -/
@[fun_prop]
theorem computableInPolyTime_leftLen {ψ : γ → QBF ℕ} {s : γ → ℕ}
    (hψ : ComputableInPolyTime ψ encIn encQBF) (hs : ComputableInPolyTime s encIn encUnary) :
    ComputableInPolyTime (fun x => leftLen (ψ x) (s x)) encIn encUnary := by
  unfold leftLen
  have h : ComputableInPolyTime (fun x => (loopInput (ψ x)).tokens) encIn
      (encList encArithToken) := by fun_prop
  exact computableInPolyTime_firstLen.comp (listDropWithInput h (unary_add' hs (const 1)))

/-- Setting a variable of a point is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_setPt {xs pt : γ → List ℕ} {v z : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hpt : ComputableInPolyTime pt encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encNat) (hz : ComputableInPolyTime z encIn encUnary) :
    ComputableInPolyTime (fun x => setPt (xs x) (pt x) (v x) (z x)) encIn
      (encList encUnary) := by
  unfold setPt
  have hzip : ComputableInPolyTime (fun x => (xs x).zip (pt x)) encIn
      (encList (encPair encNat encUnary)) := (zip encNat encUnary).comp (hxs.prod hpt)
  exact mapWithInput (f := fun x q => if q.1 = v x then z x else q.2) hzip (by fun_prop)

/-- The value of a variable at a point is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ptVal {xs pt : γ → List ℕ} {v : γ → ℕ}
    (hxs : ComputableInPolyTime xs encIn (encList encNat))
    (hpt : ComputableInPolyTime pt encIn (encList encUnary))
    (hv : ComputableInPolyTime v encIn encNat) :
    ComputableInPolyTime (fun x => ptVal (xs x) (pt x) (v x)) encIn encUnary := by
  unfold ptVal
  have hzip : ComputableInPolyTime (fun x => (xs x).zip (pt x)) encIn
      (encList (encPair encNat encUnary)) := (zip encNat encUnary).comp (hxs.prod hpt)
  exact computableInPolyTime_lookupPt hzip hv

attribute [local fun_prop] computableInPolyTime_connectiveMod computableInPolyTime_operatorMod

/-- The combination of the values of the arguments is computable in polynomial time. -/
private theorem computableInPolyTime_combineVal {m pv c₁ cL cR cA cB : γ → ℕ}
    {k : γ → ArithQBF.Kind} (hm : ComputableInPolyTime m encIn encUnary)
    (hk : ComputableInPolyTime k encIn (encFinEnum ArithQBF.Kind))
    (hpv : ComputableInPolyTime pv encIn encUnary) (h₁ : ComputableInPolyTime c₁ encIn encUnary)
    (hL : ComputableInPolyTime cL encIn encUnary) (hR : ComputableInPolyTime cR encIn encUnary)
    (hA : ComputableInPolyTime cA encIn encUnary) (hB : ComputableInPolyTime cB encIn encUnary) :
    ComputableInPolyTime (fun x => combineVal (m x) (k x) (pv x) (c₁ x) (cL x) (cR x) (cA x)
      (cB x)) encIn encUnary :=
  finite_cases (branch := fun (kk : ArithQBF.Kind) x =>
    combineVal (m x) kk (pv x) (c₁ x) (cL x) (cR x) (cA x) (cB x)) hk
    (fun kk => by cases kk <;> simp only [combineVal] <;> fun_prop)

/-- **The value of an anchored instance from the circuit's answers is computable in
polynomial time**, given a polynomial-time evaluator. -/
@[fun_prop]
private theorem computableInPolyTime_anchoredValue {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c : γ → List Bool} {k s l : γ → ℕ}
    {ψ : γ → QBF ℕ} {pt : γ → List ℕ} (hc : ComputableInPolyTime c encIn encBits)
    (hk : ComputableInPolyTime k encIn encUnary) (hψ : ComputableInPolyTime ψ encIn encQBF)
    (hs : ComputableInPolyTime s encIn encUnary) (hl : ComputableInPolyTime l encIn encUnary)
    (hpt : ComputableInPolyTime pt encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => anchoredValue ev (c x) (k x) (ψ x) (s x) (l x) (pt x)) encIn
      encUnary := by
  unfold anchoredValue
  have hxs : ComputableInPolyTime (fun x => (loopInput (ψ x)).xs) encIn (encList encNat) := by
    fun_prop
  have hh : ComputableInPolyTime (fun x => headTok (ψ x) (s x)) encIn encArithToken := by
    fun_prop
  have hkind : ComputableInPolyTime (fun x => (headTok (ψ x) (s x)).1) encIn
      (encFinEnum ArithQBF.Kind) := (fst _ _).comp hh
  have hvar : ComputableInPolyTime (fun x => (headTok (ψ x) (s x)).2) encIn encNat :=
    (snd _ _).comp hh
  have hm : ComputableInPolyTime (fun x => modulus (ψ x)) encIn encUnary := by fun_prop
  have hll : ComputableInPolyTime (fun x => leftLen (ψ x) (s x)) encIn encUnary := by fun_prop
  have hs1 : ComputableInPolyTime (fun x => s x + 1) encIn encUnary := by fun_prop
  have hl1 : ComputableInPolyTime (fun x => l x - 1) encIn encUnary := by fun_prop
  refine computableInPolyTime_combineVal hm hkind ?_ ?_ ?_ ?_ ?_ ?_
  · exact computableInPolyTime_ptVal hxs hpt hvar
  · exact computableInPolyTime_queryValue hev hc hk hψ hs1 hl1 hpt
  · exact computableInPolyTime_queryValue hev hc hk hψ hs1 hll hpt
  · exact computableInPolyTime_queryValue hev hc hk hψ (unary_add' hs1 hll)
      (unary_sub' hl1 hll) hpt
  · exact computableInPolyTime_queryValue hev hc hk hψ hs1 hl1
      (computableInPolyTime_setPt hxs hpt hvar (const 0))
  · exact computableInPolyTime_queryValue hev hc hk hψ hs1 hl1
      (computableInPolyTime_setPt hxs hpt hvar (const 1))

/-- A bit of a unary number is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bitAt {v b : γ → ℕ} (hv : ComputableInPolyTime v encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => bitAt (v x) (b x)) encIn encBool := by
  unfold bitAt
  have hfold : ComputableInPolyTime
      (fun x => (List.replicate (b x) true).foldl (fun a _ => a / 2) (v x)) encIn encUnary :=
    foldl_of_bounded_growth (encA := encBool) (encL := encList encBool)
      (list := fun x => List.replicate (b x) true) (init := v) (step := fun a _ => a / 2)
      (replicate hb (const true (encOut := encBool))) hv (by fun_prop) (growth := 0)
      (fun a _ => by simpa [encUnary_apply] using Nat.div_le_self a 2)
  exact unary_eq' (unary_mod' hfold (const 2)) (const 1)

/-- **Validity is decided in polynomial time.** -/
theorem computableInPolyTime_validB {I : γ → AnchoredInstance}
    (hI : ComputableInPolyTime I encIn encAnchoredUnary) :
    ComputableInPolyTime (fun x => validB (I x)) encIn encBool := by
  unfold validB
  have hψ : ComputableInPolyTime (fun x => (I x).formula) encIn encQBF := by fun_prop
  have hs : ComputableInPolyTime (fun x => (I x).start) encIn encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun x => (I x).len) encIn encUnary := by fun_prop
  have hpt : ComputableInPolyTime (fun x => (I x).point) encIn (encList encUnary) := by fun_prop
  have hb : ComputableInPolyTime (fun x => (I x).bit) encIn encUnary := by fun_prop
  have hclosed : ComputableInPolyTime (fun x => decide (I x).formula.Closed) encIn encBool :=
    Cslib.Complexity.TQBF.computableInPolyTime_decide_closed.comp hψ
  have hT : ComputableInPolyTime (fun x => (loopInput (I x).formula).tokens) encIn
      (encList encArithToken) := by fun_prop
  have hxs : ComputableInPolyTime (fun x => (loopInput (I x).formula).xs) encIn
      (encList encNat) := by fun_prop
  have hm : ComputableInPolyTime (fun x => modulus (I x).formula) encIn encUnary := by fun_prop
  have h1 : ComputableInPolyTime
      (fun x => decide ((I x).start < (loopInput (I x).formula).tokens.length)) encIn encBool :=
    unary_lt' hs ((length_list encArithToken).comp hT)
  have h2 : ComputableInPolyTime (fun x => decide
      (firstLen ((loopInput (I x).formula).tokens.drop (I x).start) = (I x).len)) encIn encBool :=
    unary_eq' (computableInPolyTime_firstLen.comp (listDropWithInput hT hs)) hl
  have h3 : ComputableInPolyTime
      (fun x => decide ((I x).point.length = (loopInput (I x).formula).xs.length)) encIn
      encBool :=
    unary_eq' ((length_list encUnary).comp hpt) ((length_list encNat).comp hxs)
  have h4 : ComputableInPolyTime
      (fun x => (I x).point.all fun v => decide (v < modulus (I x).formula)) encIn encBool :=
    allWith (test := fun q : ℕ × ℕ => decide (q.2 < q.1)) (par := fun x => modulus (I x).formula)
      (unary_lt' (snd encUnary encUnary) (fst encUnary encUnary)) hm hpt
  have h5 : ComputableInPolyTime (fun x => decide ((I x).bit < modulus (I x).formula)) encIn
      encBool := unary_lt' hb hm
  exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' hclosed h1) h2) h3) h4) h5

/-- The verdict on an instance is computable in polynomial time. -/
private theorem computableInPolyTime_dsrOnInstance {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c u : γ → List Bool}
    {I : γ → AnchoredInstance} (hc : ComputableInPolyTime c encIn encBits)
    (hu : ComputableInPolyTime u encIn encBits)
    (hI : ComputableInPolyTime I encIn encAnchoredUnary) :
    ComputableInPolyTime (fun x => dsrOnInstance ev (c x) (u x) (I x)) encIn encBool := by
  unfold dsrOnInstance
  have hψ : ComputableInPolyTime (fun x => (I x).formula) encIn encQBF := by fun_prop
  have hs : ComputableInPolyTime (fun x => (I x).start) encIn encUnary := by fun_prop
  have hl : ComputableInPolyTime (fun x => (I x).len) encIn encUnary := by fun_prop
  have hpt : ComputableInPolyTime (fun x => (I x).point) encIn (encList encUnary) := by fun_prop
  have hb : ComputableInPolyTime (fun x => (I x).bit) encIn encUnary := by fun_prop
  exact bool_and' (bool_and' (computableInPolyTime_validB hI)
    (decide_eq' (computableInPolyTime_encAnchored hI) hu))
    (computableInPolyTime_bitAt
      (computableInPolyTime_anchoredValue hev hc (length_bits_comp hu) hψ hs hl hpt) hb)

/-- The verdict on a word is computable in polynomial time. -/
private theorem computableInPolyTime_dsrStep {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) {c u : γ → List Bool}
    (hc : ComputableInPolyTime c encIn encBits) (hu : ComputableInPolyTime u encIn encBits) :
    ComputableInPolyTime (fun x => dsrStep ev (c x) (u x)) encIn encBool := by
  unfold dsrStep
  refine computableInPolyTime_withInstance hu (const false) ?_
  exact computableInPolyTime_dsrOnInstance hev (hc.comp (fst _ _)) (hu.comp (fst _ _))
    (snd _ _)

/-- **The downward self-reduction is computable in polynomial time.** -/
private theorem computableInPolyTime_dsrDecideWith {ev : List Bool → Bool}
    (hev : ComputableInPolyTime ev encBits encBool) :
    ComputableInPolyTime (dsrDecideWith ev) (encPair encBits encBits) encBool := by
  unfold dsrDecideWith
  have h1 : ComputableInPolyTime (fun q : List Bool × List Bool => q.1)
      (encPair encBits encBits) encBits := fst encBits encBits
  have h2 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2)
      (encPair encBits encBits) encBits := snd encBits encBits
  have h3 : ComputableInPolyTime (fun q : List Bool × List Bool => q.2.tail)
      (encPair encBits encBits) encBits := bitsTail.comp h2
  exact ite' (bitsHeadDWithInput h2 (const false))
    (hev.comp (bitsAppend h1 h3)) (computableInPolyTime_dsrStep hev h1 h3)

end PolyTime

/-! ### Correctness -/

section Correctness

/-- Horner's rule from the top bit gives a number below `2 ^ n`, modulo `m`. -/
private theorem foldl_testBit (m : ℕ) : ∀ (n v : ℕ), v < 2 ^ n →
    ((List.range n).reverse).foldl (fun acc j => (2 * acc + (v.testBit j).toNat) % m) 0 =
      v % m := by
  intro n
  induction n with
  | zero =>
    intro v hv
    obtain rfl : v = 0 := by simpa using hv
    simp
  | succ n ih =>
    intro v hv
    have hv' : v / 2 < 2 ^ n := by
      rw [pow_succ] at hv
      omega
    have h := ih (v / 2) hv'
    rw [List.foldl_reverse] at h ⊢
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    simp only [Nat.testBit_succ]
    rw [show (List.foldr (fun b a => (2 * a + ((v / 2).testBit b).toNat) % m) 0 (List.range n)) =
      v / 2 % m from h]
    have hb : (v.testBit 0).toNat = v % 2 := by
      rw [Nat.testBit_zero]
      by_cases h2 : v % 2 = 1
      · simp [h2]
      · have h3 : v % 2 = 0 := by omega
        simp [h3]
    rw [hb]
    have hmod : (2 * (v / 2 % m) + v % 2) % m = (2 * (v / 2) + v % 2) % m :=
      Nat.ModEq.add_right _ ((Nat.mod_modEq _ _).mul_left 2)
    rw [hmod]
    congr 1
    omega

/-- Halving `b` times reads the bit `b`. -/
theorem bitAt_eq (v b : ℕ) : bitAt v b = v.testBit b := by
  induction b generalizing v with
  | zero =>
    unfold bitAt
    rw [Nat.testBit_zero]
    rfl
  | succ b ih =>
    rw [Nat.testBit_succ, ← ih (v / 2)]
    simp only [bitAt, List.replicate_succ, List.foldl_cons]
    rfl

/-- The token at the start of the block of an instance for `e` is the first token of `e`. -/
theorem AnchoredInstance.IsFor.headTok_eq {I : AnchoredInstance} {e : ArithQBF ℕ}
    (h : I.IsFor e) {a : ArithQBF.Kind × ℕ} {r : List (ArithQBF.Kind × ℕ)}
    (he : e.tokens = a :: r) : headTok I.formula I.start = a := by
  obtain ⟨rest, hd, -⟩ := h
  rw [he, List.cons_append] at hd
  have hlt : I.start < (loopInput I.formula).tokens.length := by
    by_contra hge
    have := List.drop_eq_nil_of_le (not_lt.1 hge)
    rw [hd] at this
    simp at this
  have := List.drop_eq_getElem_cons hlt
  rw [hd] at this
  rw [headTok, List.getD_eq_getElem _ _ hlt]
  exact (List.cons.inj this).1.symm

/-- The length of the first argument of the connective at the start of the block of an instance
for a binary connective is the number of tokens of that argument. -/
theorem AnchoredInstance.IsFor.leftLen_eq {I : AnchoredInstance} {o : ArithQBF.Connective}
    {e₁ e₂ : ArithQBF ℕ} (h : I.IsFor (.bin o e₁ e₂)) :
    leftLen I.formula I.start = e₁.tokens.length := by
  obtain ⟨r, hd, -⟩ := h.bin_left [] 0
  unfold leftLen
  rw [show (loopInput I.formula).tokens.drop (I.start + 1) = e₁.tokens ++ r from hd,
    firstLen_tokens_append]

/-- Setting a variable of a point keeps one value for every variable. -/
private theorem length_setPt {xs pt : List ℕ} (h : pt.length = xs.length) (v z : ℕ) :
    (setPt xs pt v z).length = xs.length := by
  simp [setPt, h]

/-- Setting a variable of a point to a value below `m` keeps every value below `m`. -/
private theorem setPt_lt {xs pt : List ℕ} {m v z : ℕ} (hz : z < m) (hpt : ∀ x ∈ pt, x < m) :
    ∀ x ∈ setPt xs pt v z, x < m := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
  by_cases h : q.1 = v
  · simpa [h] using hz
  · simpa [h] using hpt _ (List.of_mem_zip hq).2

variable {ev : List Bool → Bool} {c : List Bool}

/-- **The value of a child from the answers of a circuit**: if the circuit code `c` and the
evaluator `ev` agree with the anchored language on the words of length `k`, then
`queryValue` is the value of the subformula `e` at the point, for the instances whose words are
shorter than `k`. -/
theorem queryValue_eq {k : ℕ} {ψ : QBF ℕ} {s l : ℕ} {pt : List ℕ} {e : ArithQBF ℕ}
    (hD : ∀ w : List Bool, w.length = k → (ev (c ++ w) = true ↔ w ∈ anchoredLanguage))
    (hf : (⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).IsFor e)
    (hv : ∀ j < modulus ψ, (⟨ψ, s, l, pt, j⟩ : AnchoredInstance).Valid)
    (hk : ∀ j < modulus ψ, (encAnchored ⟨ψ, s, l, pt, j⟩).length < k) :
    queryValue ev c k ψ s l pt =
      ((⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).toValue.value e).val := by
  set V : ℕ := ((⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).toValue.value e).val with hV
  have hbit : ∀ j ∈ (List.range (modulus ψ)).reverse,
      ev (c ++ padTo k (false :: encAnchored ⟨ψ, s, l, pt, j⟩)) = V.testBit j := by
    intro j hj
    rw [List.mem_reverse, List.mem_range] at hj
    have hlen : (padTo k (false :: encAnchored ⟨ψ, s, l, pt, j⟩)).length = k := by
      have := hk j hj
      simp only [padTo, List.length_append, List.length_replicate, List.length_cons]
      omega
    rw [Bool.eq_iff_iff, hD _ hlen]
    unfold padTo
    rw [replicate_append_mem_anchoredLanguage, cons_false_mem_anchoredLanguage,
      encAnchored_mem_anchoredBase (hv j hj),
      AnchoredInstance.BitSet_iff (I := ⟨ψ, s, l, pt, j⟩) hf]
    rfl
  unfold queryValue
  have hfold : List.foldl (fun acc j => (2 * acc + (ev (c ++ padTo k
        (false :: encAnchored ⟨ψ, s, l, pt, j⟩))).toNat) % modulus ψ) 0
        (List.range (modulus ψ)).reverse =
      List.foldl (fun acc j => (2 * acc + (V.testBit j).toNat) % modulus ψ) 0
        (List.range (modulus ψ)).reverse :=
    List.foldl_ext _ _ 0 (fun a j hj => by simp only [hbit j hj])
  have hlt : V < modulus ψ := by
    exact (ZMod.val_lt ((⟨ψ, s, l, pt, 0⟩ : AnchoredInstance).toValue.value e)).trans_eq
      (modulus_loopInput ψ)
  rw [hfold, foldl_testBit _ _ _ (hlt.trans Nat.lt_two_pow_self), Nat.mod_eq_of_lt hlt]

/-- The combination of values at a connective. -/
private theorem combineVal_conn (m : ℕ) (o : ArithQBF.Connective) (pv c₁ cL cR cA cB : ℕ) :
    combineVal m (connKind o) pv c₁ cL cR cA cB = connectiveMod m o cL cR := by
  cases o <;> rfl

/-- The combination of values at an operator. -/
private theorem combineVal_op (m : ℕ) (o : ArithQBF.Operator) (pv c₁ cL cR cA cB : ℕ) :
    combineVal m (opKind o) pv c₁ cL cR cA cB = operatorMod m o pv cA cB := by
  cases o <;> rfl

/-- **The value of an anchored instance from the answers on its children**: if the circuit code
`c` and the evaluator `ev` agree with the anchored language on the words of the length of the
word of the instance, then `anchoredValue` is the value of the subformula whose block the instance
is. -/
private theorem anchoredValue_eq {I : AnchoredInstance} {e : ArithQBF ℕ} (hI : I.Valid)
    (hf : I.IsFor e)
    (hD : ∀ w : List Bool, w.length = (encAnchored I).length →
      (ev (c ++ w) = true ↔ w ∈ anchoredLanguage)) :
    anchoredValue ev c (encAnchored I).length I.formula I.start I.len I.point =
      (I.toValue.value e).val := by
  obtain ⟨ψ, s, l, pt, b⟩ := I
  obtain ⟨e₀, hsub, hf₀⟩ := hI.exists_isFor
  obtain rfl : e = e₀ := (hf₀.unique hf).symm
  have hV := hI.validFor hsub hf
  have hmod : (loopInput ψ).modulus = modulus ψ := modulus_loopInput ψ
  have hclosed : ψ.Closed := hI.closed
  have hm0 : 0 < modulus ψ := (prime_modulus ψ).1.pos
  have hm1 : 1 < modulus ψ := (prime_modulus ψ).1.one_lt
  have child : ∀ (s' l' : ℕ) (pt' : List ℕ) (e' : ArithQBF ℕ), IsChild e' e →
      (⟨ψ, s', l', pt', 0⟩ : AnchoredInstance).IsFor e' →
      pt'.length = (loopInput ψ).xs.length → (∀ v ∈ pt', v < modulus ψ) →
      queryValue ev c (encAnchored ⟨ψ, s, l, pt, b⟩).length ψ s' l' pt' =
        ((⟨ψ, s', l', pt', 0⟩ : AnchoredInstance).toValue.value e').val := by
    intro s' l' pt' e' hc hf' hlen hlt
    refine queryValue_eq hD hf' (fun j hj => AnchoredInstance.IsFor.valid
      (I := ⟨ψ, s', l', pt', j⟩) hf' hclosed hlen hlt hj) fun j hj => ?_
    exact (AnchoredInstance.IsFor.length_lt (I' := ⟨ψ, s', l', pt', j⟩) hI hf hf' hc rfl hlen hlt
      hj).2
  unfold anchoredValue
  rw [← hmod]
  obtain ⟨_, -, hl⟩ := id hf
  cases e with
  | var v =>
    have hh : headTok ψ s = (.var, v) := hf.headTok_eq rfl
    rw [hh]
    simp only [combineVal]
    exact (ZMod.val_natCast (loopInput ψ).modulus (ptVal (loopInput ψ).xs pt v)).symm
  | top =>
    have hh : headTok ψ s = (.top, 0) := hf.headTok_eq rfl
    rw [hh]
    simp only [combineVal]
    exact (ZMod.val_one_eq_one_mod _).symm
  | bot =>
    have hh : headTok ψ s = (.bot, 0) := hf.headTok_eq rfl
    rw [hh]
    simp only [combineVal]
    exact ZMod.val_zero.symm
  | not e₁ =>
    have hh : headTok ψ s = (.not, 0) := hf.headTok_eq rfl
    have key := child (s + 1) (l - 1) pt e₁ (IsChild.not e₁) (hf.not pt 0) hI.point_length
      hI.point_lt
    rw [hh]
    simp only [combineVal]
    rw [key, ValueInstance.value_not _ e₁, val_one_sub]
    rfl
  | bin o e₁ e₂ =>
    have hh : headTok ψ s = (connKind o, 0) := hf.headTok_eq (tokens_bin o e₁ e₂)
    have hL := hf.bin_left pt 0
    have hR := hf.bin_right pt 0
    have hll : leftLen ψ s = e₁.tokens.length := hf.leftLen_eq
    have hl2 : l - 1 - e₁.tokens.length = e₂.tokens.length := by
      rw [tokens_bin] at hl
      simp only [List.length_cons, List.length_append] at hl
      omega
    have keyL := child (s + 1) e₁.tokens.length pt e₁ (IsChild.bin_left o e₁ e₂) hL
      hI.point_length hI.point_lt
    have keyR := child (s + 1 + e₁.tokens.length) e₂.tokens.length pt e₂
      (IsChild.bin_right o e₁ e₂) hR hI.point_length hI.point_lt
    simp only [hh, hll, hl2, keyL, keyR, combineVal_conn]
    rw [ValueInstance.value_bin _ o e₁ e₂, val_connective]
    rfl
  | op o v e₁ =>
    have hh : headTok ψ s = (opKind o, v) := hf.headTok_eq (tokens_op o v e₁)
    have hv : v ∈ (loopInput ψ).xs := hV.vars_mem v (by simp [ArithQBF.vars])
    have key₀ := child (s + 1) (l - 1) (setPt (loopInput ψ).xs pt v 0) e₁ (IsChild.op o v e₁)
      (hf.op _ 0) (length_setPt hI.point_length v 0) (setPt_lt hm0 hI.point_lt)
    have key₁ := child (s + 1) (l - 1) (setPt (loopInput ψ).xs pt v 1) e₁ (IsChild.op o v e₁)
      (hf.op _ 0) (length_setPt hI.point_length v 1) (setPt_lt hm1 hI.point_lt)
    simp only [hh, key₀, key₁, combineVal_op]
    rw [ValueInstance.value_op hI.point_length o hv e₁]
    exact (val_operator o (ptVal (loopInput ψ).xs pt v) _ _).symm

/-- **The verdict on the word of an instance**: it is in the base language exactly when
`dsrStep` accepts it, given that the circuit code agrees with the anchored language on the words
of the same length. -/
private theorem dsrStep_eq_true_iff {u : List Bool}
    (hD : ∀ w : List Bool, w.length = u.length →
      (ev (c ++ w) = true ↔ w ∈ anchoredLanguage)) :
    dsrStep ev c u = true ↔ u ∈ anchoredBase := by
  unfold dsrStep withInstance
  constructor
  · intro h
    cases hdec : rawDecoder.decode u with
    | none => rw [hdec] at h; simp at h
    | some r =>
      rw [hdec] at h
      simp only [Option.elim_some] at h
      generalize r.toInstance = I at h
      unfold dsrOnInstance at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h1, henc⟩, hbit⟩ := h
      have hvalid := validB_iff.1 h1
      obtain ⟨e, hsub, hf⟩ := hvalid.exists_isFor
      subst henc
      have hval := anchoredValue_eq hvalid hf hD
      rw [bitAt_eq, hval] at hbit
      exact (encAnchored_mem_anchoredBase hvalid).2 ⟨e, hf, hbit⟩
  · rintro ⟨I, hI, rfl, hb⟩
    have hdec : rawDecoder.decode (encAnchored I) = some I.rawOf := rawDecoder.decode_enc _
    rw [hdec]
    simp only [Option.elim_some, AnchoredInstance.rawOf_toInstance]
    unfold dsrOnInstance
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    obtain ⟨e, hf, hb'⟩ := hb
    refine ⟨⟨validB_iff.2 hI, trivial⟩, ?_⟩
    rw [bitAt_eq, anchoredValue_eq hI hf hD]
    exact hb'

end Correctness

/-! ### The downward self-reduction -/

section SelfReduction

open Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity

/-- A fixed polynomial-time evaluator of a framed circuit code followed by an input word. -/
@[expose] noncomputable def circuitEval : List Bool → Bool :=
  (mem_P.1 circuitEvalLanguage_mem_P).choose

/-- The fixed evaluator is computable in polynomial time. -/
theorem computableInPolyTime_circuitEval : ComputableInPolyTime circuitEval encBits encBool :=
  (mem_P.1 circuitEvalLanguage_mem_P).choose_spec.1

/-- The fixed evaluator decides the circuit evaluation language. -/
private theorem circuitEval_iff (w : List Bool) : w ∈ circuitEvalLanguage ↔ circuitEval w = true :=
  (mem_P.1 circuitEvalLanguage_mem_P).choose_spec.2 w

/-- A circuit code followed by an input word of the circuit's width is accepted by the evaluator
exactly when the circuit accepts that word. -/
theorem eval_evalPrefix_iff {L : Language Bool} {m : ℕ} (C : Circuit signature m 1)
    (hC : C.Computes interpretation (single (L.slice m))) {y : List Bool}
    (hy : y.length = m) : circuitEval (evalPrefix C ++ y) = true ↔ y ∈ L := by
  rw [← circuitEval_iff]
  have h := mem_circuitEvalLanguage_evalPrefix C (Cslib.BitString.ofList m y)
  rw [Cslib.BitString.ofFn_ofList hy] at h
  rw [h, hC, single_apply, Language.slice_eq_true_iff, Cslib.BitString.ofFn_ofList hy]

/-- **The downward self-reduction of the anchored language**: from the code of a circuit for the
language at length `ℓ`, decide membership at length `ℓ + 1`. -/
@[expose] noncomputable def dsrDecide : List Bool × List Bool → Bool := dsrDecideWith circuitEval

/-- **The downward self-reduction is computable in polynomial time.** -/
theorem computableInPolyTime_dsrDecide :
    ComputableInPolyTime dsrDecide (encPair encBits encBits) encBool :=
  computableInPolyTime_dsrDecideWith computableInPolyTime_circuitEval

/-- **Downward self-reducibility of the anchored language**: on a word `y` of positive length and
the code of any circuit for the language at length `|y| - 1`, `dsrDecide` decides `y`. -/
theorem dsrDecide_iff {y : List Bool} (hy : 0 < y.length)
    (D : Circuit signature (y.length - 1) 1)
    (hD : D.Computes interpretation (single (anchoredLanguage.slice (y.length - 1)))) :
    dsrDecide (evalPrefix D, y) = true ↔ y ∈ anchoredLanguage := by
  have hD' : ∀ w : List Bool, w.length = y.length - 1 →
      (circuitEval (evalPrefix D ++ w) = true ↔ w ∈ anchoredLanguage) :=
    fun w hw => eval_evalPrefix_iff D hD hw
  obtain ⟨b, y', rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hy)
  have hlen : (b :: y').length - 1 = y'.length := by simp
  cases b
  · simp only [dsrDecide, dsrDecideWith, List.headD_eq_head?_getD, List.head?_cons,
      Option.getD_some, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_one_sub_one,
      List.tail_cons]
    rw [cons_false_mem_anchoredLanguage]
    exact dsrStep_eq_true_iff fun w hw => hD' w (by omega)
  · simp only [dsrDecide, dsrDecideWith, List.headD_eq_head?_getD, List.head?_cons,
      Option.getD_some, ↓reduceIte, List.length_cons, Nat.add_one_sub_one, List.tail_cons]
    rw [cons_true_mem_anchoredLanguage]
    exact hD' y' hlen

/-- **Downward self-reducibility** in the form of the structured language: a polynomial-time `F`
decides the language at length `ℓ + 1` from the code of any circuit for the language at length
`ℓ`. -/
theorem exists_dsr_anchoredLanguage : ∃ F : List Bool × List Bool → Bool,
    ComputableInPolyTime F (encPair encBits encBits) encBool ∧
    ∀ (y : List Bool) (_ : 0 < y.length) (D : Circuit signature (y.length - 1) 1),
      D.Computes interpretation (single (anchoredLanguage.slice (y.length - 1))) →
      (F (evalPrefix D, y) = true ↔ y ∈ anchoredLanguage) :=
  ⟨dsrDecide, computableInPolyTime_dsrDecide, fun _ hy D hD => dsrDecide_iff hy D hD⟩

end SelfReduction

/-! ### Hardness -/

section Hardness

open Cslib.Complexity

/-- The instance asking for bit `0` of the value of the whole arithmetization at the origin. -/
@[expose] def rootInstance (ψ : QBF ℕ) : AnchoredInstance :=
  ⟨ψ, 0, (loopInput ψ).tokens.length, List.replicate (loopInput ψ).xs.length 0, 0⟩

/-- **The reduction from `TQBF`**: a closed formula goes to the word asking for bit `0` of the
value of its arithmetization at the origin, and a formula with a free variable to a fixed word
outside the anchored language. -/
@[expose] def tqbfToAnchored (ψ : QBF ℕ) : List Bool :=
  if ψ.Closed then false :: encAnchored (rootInstance ψ) else [false]

/-- The reduction from `TQBF` is computable in polynomial time. -/
theorem computableInPolyTime_tqbfToAnchored :
    ComputableInPolyTime tqbfToAnchored encQBF encBits := by
  unfold tqbfToAnchored rootInstance
  have hψ : ComputableInPolyTime (fun ψ : QBF ℕ => ψ) encQBF encQBF := ComputableInPolyTime.id'
  have hT : ComputableInPolyTime (fun ψ : QBF ℕ => (loopInput ψ).tokens.length) encQBF encUnary :=
    by fun_prop
  have hxs : ComputableInPolyTime (fun ψ : QBF ℕ => (loopInput ψ).xs.length) encQBF encUnary :=
    by fun_prop
  have hI : ComputableInPolyTime (fun ψ : QBF ℕ => encAnchored ⟨ψ, 0, (loopInput ψ).tokens.length,
      List.replicate (loopInput ψ).xs.length 0, 0⟩) encQBF encBits :=
    computableInPolyTime_encAnchored (encAnchoredUnary_mk_polyTime hψ (ComputableInPolyTime.const 0)
      hT (ComputableInPolyTime.replicate hxs (ComputableInPolyTime.const 0))
      (ComputableInPolyTime.const 0))
  exact ComputableInPolyTime.ite_decide TQBF.computableInPolyTime_decide_closed
    (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const false) hI)
    (ComputableInPolyTime.const [false])

/-- The root instance is the block of the whole arithmetization. -/
private theorem rootInstance_isFor (ψ : QBF ℕ) : (rootInstance ψ).IsFor (arithOf ψ) :=
  ⟨[], by simp [rootInstance, tokens_arithOf], by simp [rootInstance, tokens_arithOf]⟩

/-- The root instance of a closed formula is valid. -/
private theorem rootInstance_valid {ψ : QBF ℕ} (hψ : ψ.Closed) : (rootInstance ψ).Valid := by
  have hpos : 0 < modulus ψ := (prime_modulus ψ).1.pos
  exact (rootInstance_isFor ψ).valid hψ (by simp [rootInstance])
    (by simp [rootInstance, hpos]) (by simpa [rootInstance] using hpos)

/-- A lookup in a point whose values are all `0` is `0`. -/
private theorem lookupPt_zero (xs : List ℕ) (n w : ℕ) :
    lookupPt (xs.zip (List.replicate n 0)) w = 0 := by
  unfold lookupPt
  cases h : (xs.zip (List.replicate n 0)).find? fun q => q.1 == w with
  | none => rfl
  | some q =>
    have hq := List.mem_of_find?_eq_some h
    have := List.eq_of_mem_replicate (List.of_mem_zip hq).2
    simp [this]

/-- The empty word is not the word of an anchored instance. -/
private theorem nil_not_mem_anchoredBase : [] ∉ anchoredBase := by
  rintro ⟨I, hI, hw, -⟩
  have := length_encAnchored hI
  rw [hw] at this
  simp only [List.length_nil, anchoredLength] at this
  omega

/-- **The reduction is correct**: a formula is true exactly when its image is in the anchored
language. -/
theorem mem_TQBF_iff_tqbfToAnchored (ψ : QBF ℕ) :
    ψ ∈ TQBF ↔ tqbfToAnchored ψ ∈ anchoredLanguage := by
  unfold tqbfToAnchored
  by_cases hψ : ψ.Closed
  · simp only [hψ, ↓reduceIte]
    rw [cons_false_mem_anchoredLanguage, encAnchored_mem_anchoredBase (rootInstance_valid hψ),
      AnchoredInstance.BitSet_iff (rootInstance_isFor ψ), mem_TQBF]
    have hm1 : 1 < modulus ψ := (prime_modulus ψ).1.one_lt
    have hm1' : 1 < (rootInstance ψ).toValue.input.modulus := by
      change 1 < (loopInput ψ).modulus
      rw [modulus_loopInput]
      exact hm1
    have hpt : (rootInstance ψ).toValue.pointFun = 0 := by
      funext w
      change ((lookupPt ((loopInput ψ).xs.zip (List.replicate (loopInput ψ).xs.length 0)) w : ℕ) :
        ZMod (loopInput ψ).modulus) = 0
      rw [lookupPt_zero, Nat.cast_zero]
    have hval : (rootInstance ψ).toValue.value (arithOf ψ) =
        if ψ.eval (fun _ => false) = true then 1 else 0 := by
      change (arithOf ψ).eval (rootInstance ψ).toValue.pointFun = _
      rw [hpt, arithOf, QBF.eval_arithmetize_zero _ hψ (fun _ => false)]
    rw [hval]
    split_ifs with h
    · rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm1']
      simp [rootInstance, h, hψ]
    · rw [ZMod.val_zero]
      simp [rootInstance, h]
  · simp only [hψ, ↓reduceIte]
    rw [cons_false_mem_anchoredLanguage]
    exact ⟨fun h => absurd (mem_TQBF.1 h).1 hψ, fun h => absurd h nil_not_mem_anchoredBase⟩

/-- **`PSPACE`-hardness of the anchored language**: every language in `PSPACE`, with any encoding
of its instances, reduces to it in polynomial time (`TQBF_pspaceHard`, composed with the reduction
from `TQBF`). -/
theorem anchoredLanguage_pspaceHard : PSPACEHard encBits anchoredLanguage := by
  intro α enc A hA
  obtain ⟨g, hg, hgA⟩ := TQBF_pspaceHard enc A hA
  exact ⟨fun y => tqbfToAnchored (g y), computableInPolyTime_tqbfToAnchored.comp hg,
    fun y => (hgA y).trans (mem_TQBF_iff_tqbfToAnchored (g y))⟩

end Hardness

end Cslib.Complexity.QBFProtocol
