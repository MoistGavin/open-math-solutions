/-
Two permanent sequences can be compared using one convolution.
The comparison is exact in ℕ and works at a fixed finite order.
-/
import HessenbergExpansion
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace HT
open Finset

def weight (b : ℕ) (a : ℕ → ℕ) (i : ℕ) := b^i * a (i+1)

def conv (p q : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range (k+1), p i * q (k-i)

theorem rec_eq (b : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    value b a (k+1) = conv (weight b a) (value b a) k :=
  value_succ b a k

@[simp] theorem first (b : ℕ) (a : ℕ → ℕ) : value b a 1 = a 1 := by
  simpa [value_zero] using value_succ b a 0

theorem conv_succ (p q : ℕ → ℕ) (k : ℕ) :
    conv p q (k+1) = conv (fun i => p (i+1)) q k + p 0 * q (k+1) := by
  simp only [conv, sum_range_succ' _ (k+1), Nat.succ_sub_succ_eq_sub, Nat.sub_zero]

theorem grow (b : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    a 1 * value b a k ≤ value b a (k+1) := by
  rw [value_succ, sum_range_succ']
  simp only [pow_zero,one_mul,Nat.sub_zero]
  exact Nat.le_add_left _ _

theorem value_mono {b c n : ℕ} {a d : ℕ → ℕ}
    (hw : ∀ i < n, weight b a i ≤ weight c d i) :
    value b a n ≤ value c d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [value_zero]
    | succ k =>
      rw [rec_eq,rec_eq,conv,conv]
      refine sum_le_sum fun i hi => Nat.mul_le_mul (hw i (mem_range.mp hi)) ?_
      exact ih (k-i) (by omega) fun j hj => hw j (by omega)

section Series
open PowerSeries

theorem mk_conv (p q : ℕ → ℕ) :
    PowerSeries.mk (conv p q) = PowerSeries.mk p * PowerSeries.mk q := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_mul]
  simp only [coeff_mk]
  exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p i * q j) n).symm

theorem equation (b : ℕ) (a : ℕ → ℕ) :
    PowerSeries.mk (value b a) =
      1 + X * (PowerSeries.mk (weight b a) * PowerSeries.mk (value b a)) := by
  rw [← mk_conv]
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => simp [value_zero]
  | succ k => simp [coeff_succ_X_mul,rec_eq]

/-- No cancellation or division by a polynomial is needed. -/
theorem mix (b c : ℕ) (a d : ℕ → ℕ) (k : ℕ) :
    let t := conv (value b a) (value c d)
    value b a (k+1) + conv (weight c d) t k =
      value c d (k+1) + conv (weight b a) t k := by
  let p := PowerSeries.mk (value b a)
  let q := PowerSeries.mk (value c d)
  let f := PowerSeries.mk (weight b a)
  let g := PowerSeries.mk (weight c d)
  have main : p + X * (g * (p*q)) = q + X * (f * (p*q)) := by
    calc
      _ = p * (1 + X * (g*q)) := by ring
      _ = p * q := by rw [show 1 + X * (g*q) = q from (equation c d).symm]
      _ = (1 + X * (f*p)) * q := by rw [show 1 + X * (f*p) = p from (equation b a).symm]
      _ = _ := by ring
  have h := congrArg (coeff (k+1)) main
  simpa only [p,q,f,g,map_add,coeff_succ_X_mul,← mk_conv,coeff_mk] using h

end Series

/-- A comparison of the weights against the *same* convolution suffices. -/
theorem compare_of_conv {b c : ℕ} {a d : ℕ → ℕ} {k : ℕ}
    (h : let t := conv (value b a) (value c d)
         conv (weight b a) t k ≤ conv (weight c d) t k) :
    value b a (k+1) ≤ value c d (k+1) := by
  have H := mix b c a d k
  dsimp only at H h
  omega

theorem conv_comm (p q : ℕ → ℕ) (k : ℕ) : conv p q k = conv q p k := by
  have h : PowerSeries.mk (conv p q) = PowerSeries.mk (conv q p) := by
    rw [mk_conv, mk_conv, mul_comm]
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff k) h

/-- If consecutive weights grow by a factor at least c, the permanent
recurrence adds a further contribution from the length-one block. -/
theorem grow_more {a : ℕ → ℕ} {b c k : ℕ}
    (h : ∀ i ≤ k, c * a (i+1) ≤ b * a (i+2)) :
    (a 1 + c) * value b a (k+1) ≤ value b a (k+2) := by
  rw [rec_eq b a (k+1), conv_succ, add_mul, add_comm]
  simp only [weight, pow_zero, one_mul]
  refine Nat.add_le_add_right ?_ _
  conv_lhs => rw [rec_eq b a k]
  rw [conv, conv, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc,weight, pow_succ]
  apply Nat.mul_le_mul_right
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul_left (b^i) (h i (by simpa using hi))

theorem grow_less {a : ℕ → ℕ} {b c k : ℕ}
    (h : ∀ i ≤ k, b * a (i+2) ≤ c * a (i+1)) :
    value b a (k+2) ≤ (a 1 + c) * value b a (k+1) := by
  rw [rec_eq b a (k+1), conv_succ, add_mul, add_comm (a 1 * _)]
  simp only [weight, pow_zero, one_mul]
  refine Nat.add_le_add_right ?_ _
  conv_rhs => rw [rec_eq b a k]
  rw [conv, conv, mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc c,weight, pow_succ]
  apply Nat.mul_le_mul_right
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul_left (b^i) (h i (by simpa using hi))

end HT
