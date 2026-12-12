/-
Generating functions of the two binomial sums.
A quadratic recurrence coefficient acts by a linear combination of
F, X F' and X² F''. At low indices the second equation has a linear defect.
-/
import MatharShorter
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
noncomputable section
namespace Mathar
open PowerSeries

def generating (f : ℕ → ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => (f n : ℤ)

local notation "D" => derivative ℤ

/-- A contribution whose coefficients begin in degree i. -/
def block (F : ℤ⟦X⟧) (i : ℕ) (a b c : ℤ) : ℤ⟦X⟧ :=
  (C a * (D (D F) * X * X) + C b * (D F * X) + C c * F) * X^i

private theorem coeff_first (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (D F * X) = (n:ℤ) * coeff n F := by
  cases n with
  | zero => simp
  | succ j => rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ,mul_comm]

private theorem coeff_second (F : ℤ⟦X⟧) (n : ℕ) :
    coeff n (D (D F) * X * X) = (n:ℤ) * (n-1) * coeff n F := by
  cases n with
  | zero => simp
  | succ j =>
    rw [coeff_succ_mul_X,coeff_first,coeff_derivative,Nat.cast_succ]
    ring

theorem coeff_block (f : ℕ → ℕ) (n i : ℕ) (a b c : ℤ) :
    coeff n (block (generating f) i a b c) =
      if i ≤ n then
        (a * ((n:ℤ)-i) * (n-i-1) + b * (n-i) + c) * f (n-i)
      else 0 := by
  rw [block,coeff_mul_X_pow']
  split
  · rename_i h
    simp only [map_add,coeff_C_mul,coeff_first,coeff_second,Nat.cast_sub h,
      generating,coeff_mk]
    ring
  · rfl

def A137644.equation (F : ℤ⟦X⟧) :=
    block F 0 45 0 0 + block F 1 (-314) (-496) 0 + block F 2 (-36) 72 48 +
      block F 3 (-28) (-146) (-90) + block F 4 (-8) (-28) (-12)

def A137637.equation (F : ℤ⟦X⟧) :=
    block F 0 (-73) (-195) 48 + block F 1 140 788 930 + block F 2 1113 5691 5308 +
      block F 3 1824 10668 10604 + block F 4 1240 8376 9868 + block F 5 316 2434 3320

theorem A137644.homogeneous : equation (generating a) = 0 := by
  ext n
  simp only [equation,map_add,coeff_block,map_zero]
  by_cases e : 4 ≤ n
  · simp only [if_pos (show 0 ≤ n by omega),if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),if_pos (show 3 ≤ n by omega),if_pos e,Nat.sub_zero]
    refine Eq.trans ?_ (recurrence n e)
    ring
  · interval_cases n <;> decide

theorem A137637.inhomogeneous : equation (generating a) = C 48 * (1+X) := by
  ext n
  simp only [equation,map_add,coeff_block,coeff_C_mul,coeff_one,coeff_X]
  by_cases e : 5 ≤ n
  · simp only [if_pos (show 0 ≤ n by omega),if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),if_pos e,Nat.sub_zero,
      if_neg (show n ≠ 0 by omega),if_neg (show n ≠ 1 by omega),add_zero,mul_zero]
    refine Eq.trans ?_ (recurrence n e)
    ring
  · interval_cases n <;> decide

end Mathar
