/-
Auxiliary quadratic series. Their coefficients are defined recursively,
so existence of the two formal roots is part of the result.
-/
import TernarySeries
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open Finset PowerSeries

def rootCoeff (c : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => (if n=0 then 1 else 0) + c * rootCoeff c n +
    ∑ ij ∈ (antidiagonal n).attach, rootCoeff c ij.val.1 * rootCoeff c ij.val.2
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_self _
    | have := mem_antidiagonal.mp ij.property
      omega

def root (c : ℤ) : PS := PowerSeries.mk (rootCoeff c)

theorem root_eq (c : ℤ) : root c = X * (1 + C c * root c + (root c)^2) := by
  ext n
  cases n with
  | zero => simp [root,rootCoeff]
  | succ n =>
    rw [← pow_one (X : PS),coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,
      map_add,map_add,coeff_one,coeff_C_mul,sq,coeff_mul,root,coeff_mk,rootCoeff]
    simp only [coeff_mk]
    congr 1
    exact sum_attach (antidiagonal n) (fun ij => rootCoeff c ij.1 * rootCoeff c ij.2)

def t := root 1
def s := root 0

theorem teq : t = X*(1+t+t^2) := by simpa [t] using root_eq 1

theorem seq : s = X*(1+s^2) := by simpa [s] using root_eq 0

def J : PS := invOfUnit (1-3*X) 1
def K : PS := invOfUnit (1-2*X) 1
def R : PS := invOfUnit (1-X) 1
def L : PS := invOfUnit (1-X*t) 1

theorem jeq : (1-3*X)*J = 1 := mul_invOfUnit _ _ (by simp)
theorem keq : (1-2*X)*K = 1 := mul_invOfUnit _ _ (by simp)
theorem req : (1-X)*R = 1 := mul_invOfUnit _ _ (by simp)
theorem leq : (1-X*t)*L = 1 := mul_invOfUnit _ _ (by simp)

end TernaryPrefixes
