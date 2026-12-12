/-
Counting square-board perfect matchings with the most diagonal edges.
Dawid Ryłko's conjecture in https://oeis.org/A403080 (December 2026).
-/
import DimerBlocks

set_option autoImplicit false
namespace DiagonalDimers
open Finset

/-- For a line of length 2m, use a rectangle of m by m+1 choices.
A point (i,j) above the diagonal has the first endpoint at 2i
and the second at 2j-1. Otherwise they are at 2i+1 and 2j. -/
def put (i j : ℕ) : ℕ × ℕ :=
  if i < j then (2*i, 2*j-1) else (2*i+1, 2*j)

def take (u v : ℕ) : ℕ × ℕ := (u/2, (v+1)/2)

theorem put_valid {m i j : ℕ} (hi : i < m) (hj : j < m+1) :
    (put i j).1 < 2*m ∧ (put i j).2 < 2*m ∧ Partners (put i j).1 (put i j).2 := by
  unfold put Partners Ordered
  split_ifs <;> dsimp only <;> omega

theorem take_put (i j : ℕ) : take (put i j).1 (put i j).2 = (i,j) := by
  unfold put take
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

theorem put_take {u v : ℕ} (h : Partners u v) : put (take u v).1 (take u v).2 = (u,v) := by
  unfold Partners Ordered at h
  unfold put take
  dsimp only
  split_ifs <;> simp only [Prod.mk.injEq] <;> omega

def slotEquiv (m : ℕ) : Fin m × Fin (m+1) ≃ PairOfSlots (2*m) where
  toFun x := ⟨put x.1.val x.2.val, put_valid x.1.isLt x.2.isLt⟩
  invFun z :=
    (⟨(take z.val.1 z.val.2).1, by
        have h := z.property.1
        dsimp [take]
        omega⟩,
     ⟨(take z.val.1 z.val.2).2, by
        have h := z.property.2.1
        dsimp [take]
        omega⟩)
  left_inv x := by
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg Prod.fst (take_put x.1.val x.2.val)
    · exact congrArg Prod.snd (take_put x.1.val x.2.val)
  right_inv z := Subtype.ext (put_take z.property.2.2)

def middle (n s : ℕ) := min (2*s+1) (2*n-1-2*s)

theorem middle_width (n s : ℕ) : width n (4*s+2) = 2 * middle n s := by
  unfold width middle
  omega

theorem slot_count (n s : ℕ) :
    Nat.card (PairOfSlots (width n (4*s+2))) = middle n s * (middle n s+1) := by
  rw [middle_width, ← Nat.card_congr (slotEquiv (middle n s))]
  simp

theorem block_product (n : ℕ) :
    Nat.card (Top n) = ∏ s ∈ range n, middle n s * (middle n s+1) := by
  rw [← Nat.card_congr (blockEquiv n), Nat.card_pi]
  simp_rw [slot_count]
  exact Fin.prod_univ_eq_prod_range (fun s => middle n s * (middle n s+1)) n

theorem paired_factorial (k : ℕ) :
    ∏ s ∈ range k, (2*s+1)*(2*s+2) = (2*k).factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, ih, show 2*(k+1) = 2*k+1+1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    ring

theorem extremes (n : ℕ) :
    Nat.card (Top n) = (2*(n/2)).factorial * (2*((n+1)/2)).factorial := by
  rw [block_product]
  have split := prod_range_add (fun s => middle n s * (middle n s+1)) ((n+1)/2) (n/2)
  rw [show (n+1)/2+n/2 = n by omega] at split
  rw [split, mul_comm, ← paired_factorial, ← paired_factorial]
  congr 1
  · rw [← prod_range_reflect (fun s => (2*s+1)*(2*s+2)) (n/2)]
    apply prod_congr rfl
    intro s hs
    have := mem_range.mp hs
    rw [show middle n ((n+1)/2+s) = 2*(n/2-1-s)+1 by unfold middle; omega]
  · apply prod_congr rfl
    intro s hs
    have := mem_range.mp hs
    rw [show middle n s = 2*s+1 by unfold middle; omega]

/-- Full last-entry conjecture with n = 0 included. -/
theorem a403080 (n : ℕ) :
    Nat.card {p : Placement // Perfect n p ∧ diagCount n p = 2*n*(n-1)} =
      if n%2 = 0 then (n.factorial)^2
      else (n-1).factorial * (n+1).factorial := by
  change Nat.card (Top n) = _
  rw [extremes]
  split_ifs
  · rw [show 2*(n/2) = n by omega, show 2*((n+1)/2) = n by omega, sq]
  · rw [show 2*(n/2) = n-1 by omega, show 2*((n+1)/2) = n+1 by omega]

end DiagonalDimers
