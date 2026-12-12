/-
A family of suffix series satisfying the first-letter equations necessarily
counts the original words.
-/
import TernaryEnumeration
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open Finset PowerSeries
abbrev PS := PowerSeries ℤ

def gf : PS := PowerSeries.mk fun n => count n

def Rules (f : Tally → PS) : Prop :=
  ∀ s : Tally, f s =
    if Viable s then
      (if Full s then 1 else 0) + X*(f (bump s .a) + f (bump s .b) + f (bump s .c))
    else 0

theorem rules_count {f : Tally → PS} (h : Rules f) (s : Tally) (n : ℕ) :
    coeff n (f s) = (words s n).card := by
  induction n generalizing s with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply,h s,words]
    by_cases v : Viable s <;> by_cases e : Full s <;> simp [v,e]
  | succ n ih =>
    rw [h s]
    by_cases v : Viable s
    · rw [if_pos v,map_add,← pow_one (X : PS),coeff_X_pow_mul',if_pos (show 1 ≤ n+1 by omega),
        Nat.add_sub_cancel,map_add,map_add,ih,ih,ih,card_step v]
      by_cases e : Full s <;> simp [e,coeff_one]
    · rw [if_neg v,map_zero,words_impossible v,card_empty,Nat.cast_zero]

theorem rules_gf {f : Tally → PS} (h : Rules f) : gf = f start := by
  ext n
  rw [gf,coeff_mk,count_eq,rules_count h]

theorem gf_coeff (n : ℕ) : coeff n gf = count n := by rw [gf,coeff_mk]

theorem below_three (n : ℕ) (h : n < 3) : count n = 0 := by
  rw [count_eq]
  have split : n=0 ∨ n=1 ∨ n=2 := by omega
  rcases split with rfl|rfl|rfl <;> decide

end TernaryPrefixes
