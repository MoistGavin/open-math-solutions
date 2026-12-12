/-
Every labelling is dominated above by one of two explicit decreasing
rows and below by one of two explicit increasing rows.
-/
import HessenbergOrder

set_option autoImplicit false
namespace HT

def high (n i : ℕ) := n+1-i
def highAlt (n i : ℕ) := if i = 1 then n+1 else n+1-i
def low (i : ℕ) := i+1
def lowAlt (i : ℕ) := if i = 1 then 1 else i+1

variable {n b : ℕ} {a : ℕ → ℕ}

theorem high_labels (n : ℕ) : Labels n (n+1) (high n) := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold high <;> intros <;> omega

theorem highAlt_labels (hn : 1 ≤ n) : Labels n n (highAlt n) := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold highAlt <;> intros <;> split_ifs at * <;> omega

theorem low_labels (n : ℕ) : Labels n 1 low := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold low <;> intros <;> omega

theorem lowAlt_labels (hn : 1 ≤ n) : Labels n 2 lowAlt := by
  refine ⟨by omega, ?_, ?_⟩ <;> unfold lowAlt <;> intros <;> split_ifs at * <;> omega

theorem high_best (h : Labels n (n+1) a) :
    value (n+1) a n ≤ value (n+1) (high n) n := by
  apply descending h (high_labels n)
  · apply grows_tail (by simp [high])
    intro i hi
    unfold high
    exact (show n+1-(i+1) ≤ n+1 by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
  · intro i j hij
    unfold row high
    omega

theorem highAlt_best (hn : 1 ≤ n) (h : Labels n n a) :
    value n a n ≤ value n (highAlt n) n := by
  apply descending h (highAlt_labels hn)
  · exact grows_main _ (by simp [highAlt])
  · intro i j hij
    unfold row highAlt
    split_ifs <;> omega

theorem low_best (h : Labels n 1 a) :
    value 1 low n ≤ value 1 a n := by
  apply ascending h (low_labels n)
  · exact grows_main _ (by simp [low])
  · intro i j hij
    unfold row low
    omega

theorem lowAlt_best (hn : 1 ≤ n) (h : Labels n 2 a) :
    value 2 lowAlt n ≤ value 2 a n := by
  apply ascending h (lowAlt_labels hn)
  · apply grows_tail (by simp [lowAlt])
    intro i _
    unfold lowAlt
    split_ifs <;> omega
  · intro i j hij
    unfold row lowAlt
    split_ifs <;> omega

theorem upper_choices (hn : 1 ≤ n) (h : Labels n b a) :
    value b a n ≤ value (n+1) (high n) n ∨
    value b a n ≤ value n (highAlt n) n := by
  by_cases he : a 1 = n+1
  · have e := h.entry 1 le_rfl hn
    have hc := h.base
    right
    exact (promote h (c:=n) (by omega) (by omega)).trans
      (highAlt_best hn (h.exchange ⟨hn,by omega⟩))
  · exact Or.inl ((promote h h.base.2 he).trans (high_best (h.exchange ⟨by omega, le_rfl⟩)))

theorem lower_choices (hn : 1 ≤ n) (h : Labels n b a) :
    value 1 low n ≤ value b a n ∨ value 2 lowAlt n ≤ value b a n := by
  by_cases he : a 1 = 1
  · have e := h.entry 1 le_rfl hn
    have hc := h.base
    right
    exact (lowAlt_best hn (h.exchange ⟨by omega,by omega⟩)).trans
      (demote h (by omega) (by omega))
  · exact Or.inl ((low_best (h.exchange ⟨le_rfl,by omega⟩)).trans (demote h h.base.1 he))

end HT
