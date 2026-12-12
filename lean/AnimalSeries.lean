/-
Ordinary generating functions for finite directed animals, with integer
coefficients. The source contributes one site to the size.
-/
import AnimalEnumeration
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

set_option autoImplicit false
noncomputable section
namespace HalfAnimals

open Finset PowerSeries
abbrev PS := PowerSeries ℤ

def series (d h : ℕ) (S : Row) : PS :=
  PowerSeries.mk fun n => (configurations d h S n).card

def gf (d : ℕ) : PS := PowerSeries.mk fun n => count d n

/-- Include one empty object and index all nonempty animals by total size. -/
def P (d : ℕ) : PS := 1 + X * gf d

variable {S : Row} {d h : ℕ}

theorem series_empty (d h : ℕ) : series d h ∅ = 1 := by
  ext n
  rw [series,coeff_mk,coeff_one,configurations]
  by_cases e : n=0
  · subst n
    simp
  · simp [e]

theorem series_step (d h : ℕ) (hs : S.Nonempty) :
    series d h S = X^S.card * ∑ T ∈ (children d h S).powerset, series d (h+1) T := by
  ext n
  rw [series,coeff_mk,coeff_X_pow_mul']
  split
  · rename_i hn
    rw [card_step hs hn,Nat.cast_sum,map_sum]
    simp only [series,coeff_mk]
  · rename_i hn
    have hne := hs.ne_empty
    rw [configurations,dif_neg (by tauto),if_neg (by tauto),card_empty,Nat.cast_zero]

theorem P_eq (d : ℕ) : P d = 1 + series d 0 {0} := by
  unfold P
  congr 1
  ext n
  rw [← pow_one (X : PS),coeff_X_pow_mul',series,coeff_mk]
  cases n with
  | zero =>
    rw [configurations]
    simp
  | succ n =>
    rw [if_pos (by omega),Nat.add_sub_cancel,gf,coeff_mk,count_eq]

@[simp] theorem P_zero (d : ℕ) : constantCoeff (P d) = 1 := by simp [P]

theorem P_coeff (d n : ℕ) : coeff (n+1) (P d) = count d n := by
  rw [P,map_add,coeff_one,if_neg (by omega),zero_add,
    ← pow_one (X : PS),coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,gf,coeff_mk]

end HalfAnimals
