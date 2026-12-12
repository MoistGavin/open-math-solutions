/-
The hiccup sequence of OEIS A403092, with its original one-based recursion.
All membership tests in the generating rule use only previous terms.
-/
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Basic
import Mathlib.Order.Monotone.Basic

set_option autoImplicit false
namespace Hiccup

/-- Terms so far, most recent first. Index 0 is outside the sequence. -/
def history : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let xs := history n
    let gap := if (n+1)-5 ∈ xs then
                  if n+1 ∈ xs then 1 else 2
               else
                  if (n+1)-2 ∈ xs then 1 else 2
    (if n = 0 then 3 else xs.headD 0 + gap) :: xs

def a (n : ℕ) : ℕ := (history n).headD 0

theorem initial : a 1 = 3 := by rfl

theorem recursion (n : ℕ) (hn : 1 ≤ n) :
    a (n+1) = a n +
      if (((n+1)-5 ∈ history n ∧ n+1 ∈ history n) ∨
          ((n+1)-5 ∉ history n ∧ (n+1)-2 ∈ history n)) then 1 else 2 := by
  unfold a
  rw [history]
  simp only [List.headD_cons,if_neg (show n ≠ 0 by omega)]
  by_cases h : n-4 ∈ history n <;> simp [h]

theorem history_cons (n : ℕ) : history (n+1) = a (n+1) :: history n := by
  unfold a
  rw [history]
  rfl

theorem mem_history (x n : ℕ) :
    x ∈ history n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero =>
    rw [history]
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨i,h,h',_⟩
    omega
  | succ n ih =>
    rw [history_cons,List.mem_cons,ih]
    constructor
    · rintro (h|⟨i,h1,h2,h3⟩)
      · exact ⟨n+1, by omega, by omega,h.symm⟩
      · exact ⟨i,h1,by omega,h3⟩
    · rintro ⟨i,h1,h2,h3⟩
      by_cases hi : i = n+1
      · exact .inl (hi ▸ h3.symm)
      · exact .inr ⟨i,h1,by omega,h3⟩

theorem inc (n : ℕ) : a n + 1 ≤ a (n+1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [recursion (n+1) (by omega)]
    split <;> omega

theorem strict : StrictMono a := strictMono_nat_of_lt_succ inc

theorem above {n : ℕ} (hn : 1 ≤ n) : n+2 ≤ a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n=0
    · subst n
      exact le_of_eq initial.symm
    · have := ih (by omega)
      have := inc n
      omega

def Hit (x : ℕ) : Prop := ∃ i, 1 ≤ i ∧ a i = x
def Hole (x : ℕ) : Prop := ¬Hit x

theorem mem_iff_hit {x n : ℕ} (hx : x ≤ n+1) : x ∈ history n ↔ Hit x := by
  rw [mem_history]
  constructor
  · rintro ⟨i,h1,_,h2⟩
    exact ⟨i,h1,h2⟩
  · rintro ⟨i,h1,h2⟩
    have := above h1
    exact ⟨i,h1,by omega,h2⟩

theorem step {n : ℕ} (hn : 2 ≤ n) :
    (a n = a (n-1)+1 ∧ ((Hit (n-5) ∧ Hit n) ∨ (Hole (n-5) ∧ Hit (n-2)))) ∨
    (a n = a (n-1)+2 ∧ ((Hit (n-5) ∧ Hole n) ∨ (Hole (n-5) ∧ Hole (n-2)))) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [recursion _ (by omega)]
    simp only [Nat.succ_sub_one, Hole]
    split
    · rename_i h
      rw [mem_iff_hit (by omega),mem_iff_hit (by omega),mem_iff_hit (by omega)] at h
      exact .inl ⟨rfl,h⟩
    · rename_i h
      simp only [mem_iff_hit (x:=n+1-5) (n:=n) (by omega),
        mem_iff_hit (x:=n+1) (n:=n) (by omega),
        mem_iff_hit (x:=n+1-2) (n:=n) (by omega)] at h
      right
      refine ⟨rfl, ?_⟩
      tauto

end Hiccup
