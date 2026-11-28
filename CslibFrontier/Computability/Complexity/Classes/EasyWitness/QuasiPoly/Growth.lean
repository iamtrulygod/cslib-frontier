/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import Mathlib.Algebra.Order.Group.Nat
import CslibFrontier.Foundations.Data.Nat.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-polynomial bounds

For `u ≥ 2`, a number `a` has the quasi-polynomial bound `QuasiPolyBound u a e` when
`a ≤ 2 ^ u ^ e`. With `u = log₂ n + 1` these are the sizes `2 ^ O((log n) ^ e)` of
quasi-polynomial time [MurrayWilliams2018]. The bounds are closed under sums, products and powers
by raising the exponent, so no constants need to be tracked.

## Main definitions

* `Cslib.Complexity.EasyWitness.QuasiPoly.QuasiPolyBound`: the bound.

## References

* [C. D. Murray, R. R. Williams, *Circuit lower bounds for nondeterministic quasi-polytime: an
  easy witness lemma for NP and NQP*][MurrayWilliams2018]
-/

@[expose] public section

namespace Cslib.Complexity.EasyWitness.QuasiPoly

/-- `QuasiPolyBound u a e` says `a ≤ 2 ^ u ^ e`: `a` is quasi-polynomial of degree `e` in `u`. -/
def QuasiPolyBound (u a e : ℕ) : Prop := a ≤ 2 ^ u ^ e

variable {u a b e e₁ e₂ : ℕ}

namespace QuasiPolyBound

/-- Raising the exponent preserves a bound. -/
theorem mono (hu : 2 ≤ u) (h : QuasiPolyBound u a e₁) (he : e₁ ≤ e₂) :
    QuasiPolyBound u a e₂ :=
  h.trans (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) he))

/-- A product of bounded numbers is bounded. -/
theorem mul (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a * b) (max e₁ e₂ + 1) := by
  have h1 : u ^ e₁ ≤ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : u ^ e₂ ≤ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * u ^ max e₁ e₂ ≤ u ^ (max e₁ e₂ + 1) := by
    rw [pow_succ, mul_comm (u ^ _)]
    exact Nat.mul_le_mul_right _ hu
  calc a * b ≤ 2 ^ u ^ e₁ * 2 ^ u ^ e₂ := Nat.mul_le_mul ha hb
    _ = 2 ^ (u ^ e₁ + u ^ e₂) := (pow_add _ _ _).symm
    _ ≤ 2 ^ u ^ (max e₁ e₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A sum of bounded numbers is bounded. -/
theorem add (hu : 2 ≤ u) (ha : QuasiPolyBound u a e₁) (hb : QuasiPolyBound u b e₂) :
    QuasiPolyBound u (a + b) (max e₁ e₂ + 1) := by
  have h1 : u ^ e₁ ≤ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : u ^ e₂ ≤ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have h3 : 2 * u ^ max e₁ e₂ ≤ u ^ (max e₁ e₂ + 1) := by
    rw [pow_succ, mul_comm (u ^ _)]
    exact Nat.mul_le_mul_right _ hu
  have h4 : 1 ≤ u ^ max e₁ e₂ := Nat.one_le_pow _ _ (by omega)
  have h5 : 2 ^ u ^ e₁ ≤ 2 ^ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by norm_num) h1
  have h6 : 2 ^ u ^ e₂ ≤ 2 ^ u ^ max e₁ e₂ := Nat.pow_le_pow_right (by norm_num) h2
  calc a + b ≤ 2 ^ u ^ max e₁ e₂ + 2 ^ u ^ max e₁ e₂ :=
        Nat.add_le_add (ha.trans h5) (hb.trans h6)
    _ = 2 ^ (u ^ max e₁ e₂ + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ u ^ (max e₁ e₂ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- A power of a bounded number is bounded. -/
theorem pow (hu : 2 ≤ u) (ha : QuasiPolyBound u a e) (d : ℕ) :
    QuasiPolyBound u (a ^ d) (e + d) := by
  calc a ^ d ≤ (2 ^ u ^ e) ^ d := Nat.pow_le_pow_left ha d
    _ = 2 ^ (d * u ^ e) := by rw [← pow_mul, mul_comm]
    _ ≤ 2 ^ u ^ (e + d) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_pow_le_pow_of_add_le hu (by omega))

/-- A constant is bounded. -/
theorem const (hu : 2 ≤ u) (c : ℕ) : QuasiPolyBound u c c :=
  ((Nat.lt_two_pow_self (n := c)).le).trans (Nat.pow_le_pow_right (by norm_num)
    ((Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left hu c)))

end QuasiPolyBound

/-- A multiple of a quasi-polynomial bound is bounded. -/
theorem QuasiPolyBound.of_le_mul (hu : 2 ≤ u) {c : ℕ} (h : a ≤ c * 2 ^ u ^ e) :
    QuasiPolyBound u a (e + c) := by
  have h1 : c < 2 ^ c := Nat.lt_two_pow_self
  have h2 : 2 ^ c ≤ 2 ^ u ^ c :=
    Nat.pow_le_pow_right (by norm_num) ((Nat.lt_two_pow_self (n := c)).le.trans
      (Nat.pow_le_pow_left hu c))
  have h3 : 1 ≤ u ^ e := Nat.one_le_pow _ _ (by omega)
  have h4 : u ^ e + c ≤ u ^ (e + c) := by
    have hc1 : c + 1 ≤ u ^ c := h1.trans_le (Nat.pow_le_pow_left hu c)
    calc u ^ e + c ≤ (c + 1) * u ^ e := by nlinarith [Nat.mul_le_mul_left c h3]
      _ ≤ u ^ c * u ^ e := Nat.mul_le_mul_right _ hc1
      _ = u ^ (e + c) := by rw [pow_add, mul_comm]
  calc a ≤ c * 2 ^ u ^ e := h
    _ ≤ 2 ^ c * 2 ^ u ^ e := Nat.mul_le_mul_right _ h1.le
    _ = 2 ^ (u ^ e + c) := by rw [← pow_add, add_comm]
    _ ≤ 2 ^ u ^ (e + c) := Nat.pow_le_pow_right (by norm_num) h4

end Cslib.Complexity.EasyWitness.QuasiPoly
