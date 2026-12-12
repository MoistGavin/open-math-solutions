/-
Quadratic error control for the cubic location of each generation.
The extra square (j+8+r)^2 only changes at mergers.
-/
import HiccupRounds

set_option autoImplicit false
namespace Hiccup

structure Stage (z r j : ℕ) : Prop extends Round z r j where
  lowerZ : (j+8)^3 ≤ 12*z + 8*(j+8)^2
  upperZ : 12*z ≤ (j+8)^3 + 8*(j+8)^2 + 8*(j+8+r)^2

variable {z r j n : ℕ}

theorem first_stage : Stage 69 7 1 := ⟨first_round,by decide,by decide⟩

theorem Stage.next (h : Stage z r j) :
    Stage (nextZ z r j) (nextR r j) (nextJ r j) := by
  have hn := h.lowerZ
  have hx := h.upperZ
  have hr := h.small
  have hj := h.sum
  refine ⟨h.toRound.next,?_,?_⟩
  · cases r with
    | zero =>
      obtain ⟨k,hk⟩ : ∃ k, j=k+8 := ⟨j-8,by omega⟩
      subst j
      simp only [nextZ,nextJ,if_true]
      rw [show k+8-1=k+7 by omega]
      nlinarith [(extent_squares (k+8)).2,Nat.zero_le (k^2),Nat.zero_le k]
    | succ r =>
      simp only [nextZ,nextJ,if_neg (Nat.succ_ne_zero r)]
      nlinarith [(extent_squares j).2,Nat.zero_le j,Nat.zero_le r]
  · cases r with
    | zero =>
      obtain ⟨k,hk⟩ : ∃ k, j=k+8 := ⟨j-8,by omega⟩
      subst j
      simp only [nextZ,nextJ,nextR,if_true]
      rw [show k+8-1=k+7 by omega]
      nlinarith [(extent_squares (k+8)).1,Nat.zero_le (k^2),Nat.zero_le k]
    | succ r =>
      simp only [nextZ,nextJ,nextR,if_neg (Nat.succ_ne_zero r),Nat.succ_sub_one]
      nlinarith [(extent_squares j).1,Nat.zero_le j]

theorem locate (hn : 71 ≤ n) :
    ∃ z r j, Stage z r j ∧ z+2 ≤ n ∧ n < nextZ z r j+2 := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨69,7,1,first_stage,by decide,by decide⟩
  | succ n _ ih =>
    obtain ⟨z,r,j,h,lo,hi⟩ := ih
    by_cases b : n+1 < nextZ z r j+2
    · exact ⟨z,r,j,h,by omega,b⟩
    · have := nextZ_grows (nextZ z r j) (nextR r j) (nextJ r j)
      exact ⟨_,_,_,h.next,by omega,by omega⟩

end Hiccup
