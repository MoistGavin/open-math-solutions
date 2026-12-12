/-
The unique minimum and the next distinct permanent of an upper
Hessenberg–Toeplitz matrix using the labels 1,…,n+1, in every order n ≥ 3.
-/
import HessenbergGap

set_option autoImplicit false
namespace HT
open Finset

variable {n b : ℕ} {a : ℕ → ℕ}

private theorem small_pos (j : ℕ) : 1 ≤ small j := by
  induction j with
  | zero => rw [small_zero]
  | succ j ih =>
    have h : 2 * small j ≤ small (j+1) := grow 1 low j
    omega

theorem other_gap (n : ℕ) (hn : 3 ≤ n) : small n + 3 ≤ other n := by
  match n with
  | 0 | 1 | 2 => omega
  | 3 =>
    have ho : other 3 = 29 := by
      have h : value 2 lowAlt 2 = 7 := other_two
      simpa [other, h, value_zero, lowAlt, sum_range_succ] using value_succ 2 lowAlt 2
    have hs := small_recurrence 0
    norm_num [small_two,small_one] at hs
    omega
  | k+4 =>
    have h₁ := least_of_two (k+2) (by omega)
    have h₂ := least_of_two (k+3) (by omega)
    have h₃ : 2 * small (k+1) ≤ small (k+2) := grow 1 low (k+1)
    have h₄ := small_pos (k+1)
    have er := small_recurrence (k+1)
    have eu := small_upper (k+2)
    have el := other_lower (k+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at er eu el
    omega

private theorem power3 (i : ℕ) : i+3 ≤ 3^(i+1) := by
  induction i with
  | zero => decide
  | succ i ih => rw [pow_succ]; omega

private theorem pointwise (hb : 3 ≤ b) (ha : 2 ≤ a 1) (h : Labels n b a)
    (i : ℕ) (hi : i < n) : weight 1 low i ≤ weight b a i := by
  have hx := (h.entry (i+1) (by omega) hi).1
  simp only [weight,low,one_pow,one_mul]
  cases i with
  | zero => simpa
  | succ i =>
    exact (power3 i).trans ((Nat.pow_le_pow_left hb (i+1)).trans (Nat.le_mul_of_pos_right _ hx))

private theorem base_gap (hn : 3 ≤ n) (hb : 3 ≤ b) (ha : 2 ≤ a 1) (h : Labels n b a) :
    small n + 3 ≤ value b a n := by
  obtain _|k := n
  · omega
  let extra (i : ℕ) := if i = 2 then 3 else 0
  have he : ∑ i ∈ range (k+1), extra i = 3 := by simp [extra]; omega
  have hv (l : ℕ) (hl : l ≤ k) : small l ≤ value b a l :=
    value_mono fun i hi => pointwise hb ha h i (by omega)
  change value 1 low (k+1) + 3 ≤ value b a (k+1)
  rw [rec_eq,rec_eq,conv,conv,← he, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hm := hv (k-i) (by omega)
  by_cases e : i = 2
  · subst i
    have hx := (h.entry 3 (by omega) hn).1
    have hw : 9 ≤ weight b a 2 :=
      (Nat.pow_le_pow_left hb 2).trans (Nat.le_mul_of_pos_right _ hx)
    have hg := Nat.mul_le_mul hw hm
    have hp := small_pos (k-2)
    change 4 * small (k-2) + 3 ≤ _
    omega
  · simp only [extra,if_neg e,add_zero]
    exact Nat.mul_le_mul (pointwise hb ha h i (mem_range.mp hi)) hm

/-- Rigidity concerns the n+1 assigned entries. The row function can
have arbitrary values outside the matrix. -/
theorem gap (hn : 3 ≤ n) (h : Labels n b a)
    (hne : ¬(b = 1 ∧ row n a = row n low)) :
    small n + 3 ≤ value b a n := by
  have hb := h.base
  have ha := h.entry 1 le_rfl (by omega)
  by_cases e : b = 1
  · subst b
    exact row_gap (by omega) h (fun he => hne ⟨rfl,he⟩)
  by_cases e₁ : a 1 = 1
  · have h₂ := h.exchange (c:=2) ⟨by omega,by omega⟩
    exact (other_gap n hn).trans ((lowAlt_best (by omega) h₂).trans
      (demote h (by omega) (by omega)))
  by_cases e₂ : b = 2
  · subst b
    have hl := h.exchange (c:=1) ⟨le_rfl,by omega⟩
    have hne' : row n (exchange 2 1 a) ≠ row n low := by
      intro eq
      have h0 := congrFun eq (⟨0,by omega⟩ : Fin n)
      simp only [row,low,exchange,Equiv.swap_apply_def,Nat.zero_add,if_neg ha.2.2,if_neg e₁] at h0
      omega
    exact (row_gap (by omega) hl hne').trans (demote h (by omega) e₁)
  exact base_gap hn (by omega) (by omega) h

theorem minimum_unique (hn : 3 ≤ n) (h : Labels n b a) :
    (board b a n).permanent = minSeq n ↔ b = 1 ∧ row n a = row n low := by
  rw [minSeq, if_neg (by omega)]
  change value b a n = small n ↔ _
  constructor
  · intro e
    by_contra ne
    have := gap hn h ne
    omega
  · rintro ⟨rfl,he⟩
    have hw (i : ℕ) (hi : i < n) : weight 1 a i = weight 1 low i :=
      congrArg (fun z => 1^i * z) (congrFun he ⟨i,hi⟩)
    exact le_antisymm (value_mono fun i hi => (hw i hi).le)
      (value_mono fun i hi => (hw i hi).ge)

/-- Exchange the last two entries of the minimizing row. -/
def nextRow (n j : ℕ) := if j = n-1 then n+1 else if j = n then n else j+1

theorem next_labels (hn : 3 ≤ n) : Labels n 1 (nextRow n) := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold nextRow <;> intros <;> split_ifs at * <;> omega

theorem next_value (n : ℕ) (hn : 3 ≤ n) :
    value 1 (nextRow n) n = small n + 3 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  let d := nextRow (k+3)
  let t := conv small (value 1 d)
  have h₀ : t 0 = 1 := by simp [t,conv,small_zero,value_zero]
  have hd : d 1 = 2 := by unfold d nextRow; split_ifs <;> omega
  have h₁ : t 1 = 4 := by simp [t,conv,sum_range_succ,small_zero,small_one,hd,value_zero]
  have prefix_eq :
      (∑ i ∈ range (k+1), weight 1 d i * t (k+2-i)) =
        ∑ i ∈ range (k+1), weight 1 low i * t (k+2-i) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    simp only [weight,d,nextRow,low,if_neg (show i+1 ≠ k+3-1 by omega),
      if_neg (show i+1 ≠ k+3 by omega)]
  have h := mix 1 1 low d (k+2)
  change small (k+3) + conv (weight 1 d) t (k+2) =
    value 1 d (k+3) + conv (weight 1 low) t (k+2) at h
  rw [conv,conv,sum_range_succ _ (k+2),sum_range_succ _ (k+2),
    sum_range_succ _ (k+1),sum_range_succ _ (k+1),prefix_eq] at h
  have d₁ : weight 1 d (k+1) = k+4 := by simp [weight,d,nextRow,Nat.add_assoc]
  have d₂ : weight 1 d (k+2) = k+3 := by simp [weight,d,nextRow,Nat.add_assoc]
  rw [d₁,d₂,show k+2-(k+1) = 1 by omega, Nat.sub_self,h₀,h₁] at h
  simp only [weight,low,one_pow,one_mul,mul_one, Nat.add_assoc,Nat.reduceAdd] at h
  change value 1 d (k+3) = _
  omega

theorem second_minimum (hn : 3 ≤ n) :
    IsLeast {m ∈ possible n | minSeq n < m} (minSeq n + 3) := by
  constructor
  · refine ⟨⟨1,nextRow n, next_labels hn, ?_⟩, by omega⟩
    rw [minSeq,if_neg (by omega)]
    exact (next_value n hn).symm
  · rintro m ⟨⟨b,a,h,rfl⟩,hl⟩
    have hne := mt (minimum_unique hn h).mpr (ne_of_gt hl)
    rw [minSeq,if_neg (by omega)]
    exact gap hn h hne

end HT
