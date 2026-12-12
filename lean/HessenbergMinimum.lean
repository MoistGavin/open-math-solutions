/-
OEIS A403329. Exact minimum and recurrence, for all matrix orders ≥ 2.
The isolated term at order one is treated separately.
-/
import HessenbergCandidates

set_option autoImplicit false
namespace HT
open Finset

/-- All possible permanents, given distinct labels from 1 to n+1. -/
def possible (n : ℕ) : Set ℕ :=
  {v | ∃ (b : ℕ) (a : ℕ → ℕ), Labels n b a ∧ v = (board b a n).permanent}

def small (n : ℕ) := value 1 low n
def other (n : ℕ) := value 2 lowAlt n

theorem small_zero : small 0 = 1 := value_zero _ _
theorem small_one : small 1 = 2 := by simp [small, low]
theorem other_one : other 1 = 1 := by simp [other, lowAlt]

private theorem sum_form (k : ℕ) :
    small (k+2) = 3 * small (k+1) + conv (fun _ => 1) small k := by
  have e : conv (fun i => weight 1 low (i+1)) small k =
      conv (weight 1 low) small k + conv (fun _ => 1) small k := by
    rw [conv,conv,conv, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp [weight,low,add_mul]
  have s : conv (weight 1 low) small k = small (k+1) := (rec_eq _ _ _).symm
  change value 1 low (k+2) = _
  rw [rec_eq 1 low (k+1),conv_succ]
  change conv (fun i => weight 1 low (i+1)) small k + 2 * small (k+1) = _
  rw [e,s]
  ring

theorem small_two : small 2 = 7 := by
  simpa [conv,small_one,small_zero] using sum_form 0

theorem small_recurrence (k : ℕ) :
    small (k+3) + 2 * small (k+1) = 4 * small (k+2) := by
  have h := sum_form (k+1)
  rw [conv_succ,one_mul] at h
  simp only [Nat.add_assoc, Nat.reduceAdd] at h
  have := sum_form k
  omega

theorem small_upper (k : ℕ) : small (k+1) ≤ 4 * small k := by
  match k with
  | 0 => rw [small_one, small_zero]; decide
  | 1 => rw [small_two, small_one]; decide
  | k+2 => have := small_recurrence k; simp only [Nat.add_assoc,Nat.reduceAdd]; omega

theorem other_lower (k : ℕ) : 3 * other (k+1) + 4 * other k ≤ other (k+2) := by
  let extra (i : ℕ) := if i = 0 then 4 * other k else 0
  have e : 2 * conv (weight 2 lowAlt) other k + 4 * other k ≤
      conv (fun i => weight 2 lowAlt (i+1)) other k := by
    have he : ∑ i ∈ range (k+1), extra i = 4 * other k := by simp [extra]
    rw [← he,conv,conv,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    cases i with
    | zero =>
      simp [extra,weight,lowAlt]
      omega
    | succ i =>
      simp only [extra,Nat.succ_ne_zero,if_false,add_zero]
      rw [← mul_assoc, weight,weight,pow_succ' 2 (i+1),← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by simp [lowAlt]))
  have s : conv (weight 2 lowAlt) other k = other (k+1) := (rec_eq _ _ _).symm
  rw [s] at e
  have h : other (k+2) = conv (fun i => weight 2 lowAlt (i+1)) other k +
      1 * other (k+1) := (rec_eq 2 lowAlt (k+1)).trans (conv_succ _ _ _)
  omega

theorem other_two : other 2 = 7 := by
  simpa [other, value_zero, lowAlt, sum_range_succ] using value_succ 2 lowAlt 1

theorem least_of_two (n : ℕ) (hn : 2 ≤ n) : small n ≤ other n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => omega
    | 2 => rw [small_two,other_two]
    | 3 =>
      have e := other_lower 1
      have f := small_recurrence 0
      have := other_one
      have := other_two
      have := small_one
      have := small_two
      norm_num at e f
      omega
    | k+4 =>
      have := ih (k+2) (by omega) (by omega)
      have := ih (k+3) (by omega) (by omega)
      have er := small_recurrence (k+1)
      have eu := small_upper (k+2)
      have el := other_lower (k+2)
      simp only [Nat.add_assoc, Nat.reduceAdd] at er eu el
      omega

/-- The OEIS sequence has initial terms 1, 1, 7, 24, 82, … . -/
def minSeq (n : ℕ) := if n = 1 then 1 else small n

theorem a403329 (n : ℕ) : IsLeast (possible n) (minSeq n) := by
  by_cases e : n = 1
  · subst n
    simp only [minSeq, if_true]
    refine ⟨⟨2,lowAlt, lowAlt_labels le_rfl, other_one.symm⟩, ?_⟩
    rintro v ⟨b,a,h,rfl⟩
    change 1 ≤ value b a 1
    rw [first]
    exact (h.entry 1 le_rfl le_rfl).1
  · rw [minSeq, if_neg e]
    refine ⟨⟨1,low,low_labels n,rfl⟩, ?_⟩
    rintro v ⟨b,a,h,rfl⟩
    change small n ≤ value b a n
    by_cases h0 : n = 0
    · simp [h0,small_zero,value_zero]
    · rcases lower_choices (by omega) h with h|h
      · exact h
      · exact (least_of_two n (by omega)).trans h

theorem a403329_recurrence (k : ℕ) :
    minSeq (k+4) + 2 * minSeq (k+2) = 4 * minSeq (k+3) := by
  simpa [minSeq] using small_recurrence (k+1)

end HT
