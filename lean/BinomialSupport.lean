/-
Finite telescoping for shifted binomial sums. Setting the reciprocal
factorial to zero on negative integers handles all end effects.
-/
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace BinomialSupport

open Finset

def fac (n : ℕ) : ℚ := n.factorial

def rf (z : ℤ) : ℚ := if 0≤z then (fac z.toNat)⁻¹ else 0

theorem rf_neg {z : ℤ} (hz : z<0) : rf z=0 := by
  rw [rf,if_neg (not_le.mpr hz)]

theorem rf_nat (n : ℕ) : rf n = (fac n)⁻¹ := by simp [rf]

theorem fac_nonzero (n : ℕ) : fac n ≠ 0 := by
  unfold fac
  exact_mod_cast Nat.factorial_ne_zero n

theorem fac_add (n : ℕ) : fac (n+1) = (n+1:ℚ)*fac n := by
  simp [fac,Nat.factorial_succ]

theorem rf_step (z : ℤ) : rf (z-1) = (z:ℚ)*rf z := by
  by_cases h : 0<z
  · obtain ⟨n,hn⟩ : ∃ n : ℕ, z=↑(n+1) := ⟨z.toNat-1,by omega⟩
    rw [hn,show (↑(n+1):ℤ)-1=n by omega,rf_nat,rf_nat,fac_add]
    push_cast
    have hn' : (n:ℚ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    field_simp
  · rw [rf_neg (by omega)]
    by_cases h' : z=0
    · simp [h']
    · rw [rf_neg (by omega),mul_zero]

theorem rf_push (k : ℕ) : ((k:ℚ)+1)*rf ((k+1:ℕ):ℤ) = rf k := by
  have h := rf_step ((k+1:ℕ):ℤ)
  rw [show ((k+1:ℕ):ℤ)-1=k by omega] at h
  rw [h]
  push_cast
  rfl

theorem rf_push_two (k : ℕ) :
    ((k:ℚ)+1)*(k+2)*rf ((k+2:ℕ):ℤ) = rf k := by
  rw [show k+2=k+1+1 by omega,show (k:ℚ)+2=(k+1:ℕ)+1 by push_cast; ring,
    mul_assoc,rf_push,rf_push]

/-- Falling factorial in a rational variable. -/
def down (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | i+1 => down x i * (x-i)

theorem rf_drop (z : ℤ) (i : ℕ) : rf (z-i) = down z i * rf z := by
  induction i with
  | zero => simp [down]
  | succ i ih =>
    rw [Nat.cast_succ,← sub_sub,rf_step,ih,down]
    push_cast
    ring

theorem fac_drop (m i : ℕ) (hi : i ≤ m) : fac m = down m i * fac (m-i) := by
  induction i with
  | zero => simp [down]
  | succ i ih =>
    have h : m-i = m-(i+1)+1 := by omega
    rw [ih (by omega),h,fac_add,down]
    push_cast [Nat.cast_sub hi]
    ring

theorem choose_rf (m k : ℕ) : (m.choose k : ℚ) = fac m * rf k * rf ((m:ℤ)-k) := by
  by_cases h : k ≤ m
  · rw [← Nat.cast_sub h,rf_nat,rf_nat]
    have hh : (m.choose k:ℚ)*fac k*fac (m-k) = fac m := by
      unfold fac
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    rw [← hh]
    field_simp [fac_nonzero]
  · rw [Nat.choose_eq_zero_of_lt (by omega),rf_neg (z:=(m:ℤ)-k) (by omega)]
    simp

def padded (f : ℕ → ℕ → ℕ) (n k : ℕ) : ℚ := if k ≤ n then f n k else 0

theorem sum_padded (f : ℕ → ℕ → ℕ) {l n : ℕ} (hl : n ≤ l) :
    ((∑ k ∈ range (n+1), f n k : ℕ) : ℚ) = ∑ k ∈ range (l+1), padded f n k := by
  rw [Nat.cast_sum]
  calc
    _ = ∑ k ∈ range (n+1), padded f n k := by
      apply sum_congr rfl
      intro k hk
      rw [padded,if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := sum_subset (range_mono (by omega)) (by
      intro k _ hk
      rw [mem_range] at hk
      rw [padded,if_neg (by omega)])

theorem cancel_differences (u : ℕ → ℚ) (n : ℕ) (h0 : u 0=0) (h1 : u (n+1)=0) :
    ∑ k ∈ range (n+1), (u (k+1)-u k) = 0 := by
  rw [sum_range_sub,h0,h1,sub_zero]

end BinomialSupport
