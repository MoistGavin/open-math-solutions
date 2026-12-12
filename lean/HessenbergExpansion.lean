/- The upper Hessenberg–Toeplitz permanent. Column expansion from the
permutation sum, including empty matrices. Prepared with Codex Cloud. -/
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
namespace HT

def board (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i.val ≤ j.val then a (j.val + 1 - i.val)
    else if i.val = j.val + 1 then b else 0

def value (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℕ := (board b a n).permanent

theorem value_zero (b : ℕ) (a : ℕ → ℕ) : value b a 0 = 1 :=
  Matrix.permanent_isEmpty

-- Swapping the chosen row with row zero before deleting it avoids reindexing.
private theorem expand {n : ℕ} (M : Matrix (Fin (n+1)) (Fin (n+1)) ℕ) :
    M.permanent = ∑ i : Fin (n+1), M i 0 *
      (M.submatrix (fun x : Fin n => Equiv.swap 0 i x.succ) Fin.succ).permanent := by
  rw [Matrix.permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.permanent, Finset.mul_sum, Fin.prod_univ_succ,
    Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
    Matrix.submatrix_apply]

private def shifted (b : ℕ) (a : ℕ → ℕ) (s n : ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j => if i.val = 0 then a (s + (j.val + 1)) else board b a n i j

private theorem shift_zero (b : ℕ) (a : ℕ → ℕ) (n : ℕ) :
    shifted b a 0 n = board b a n := by
  ext i j
  by_cases h : i.val = 0 <;> simp [shifted, board, h]
  omega

private theorem diagonalMinor (b : ℕ) (a : ℕ → ℕ) (s n : ℕ) :
    (shifted b a s (n+1)).submatrix
      (fun x : Fin n => Equiv.swap 0 0 x.succ) Fin.succ = board b a n := by
  ext i j
  simp [shifted, board, Nat.succ_sub_succ_eq_sub]

private theorem lowerMinor (b : ℕ) (a : ℕ → ℕ) (s n : ℕ) :
    (shifted b a s (n+2)).submatrix
      (fun x : Fin (n+1) => Equiv.swap 0 (Fin.succ 0) x.succ) Fin.succ =
      shifted b a (s+1) (n+1) := by
  ext i j
  cases i using Fin.cases with
  | zero => simp [shifted, Nat.add_assoc, Nat.add_comm 1]
  | succ i =>
    rw [Matrix.submatrix_apply, Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (by intro e; exact Fin.succ_ne_zero _ (Fin.succ_injective _ e))]
    simp [shifted, board, Nat.succ_sub_succ_eq_sub]

private theorem step (b : ℕ) (a : ℕ → ℕ) (s n : ℕ) :
    (shifted b a s (n+2)).permanent =
      a (s+1) * value b a (n+1) + b * (shifted b a (s+1) (n+1)).permanent := by
  rw [expand, Fin.sum_univ_succ, Fin.sum_univ_succ, diagonalMinor, lowerMinor]
  have hz (i : Fin n) : shifted b a s (n+2) i.succ.succ 0 = 0 := by
    simp [shifted, board]
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero]
  simp [shifted, board, value]

private theorem shifted_sum (b : ℕ) (a : ℕ → ℕ) (k s : ℕ) :
    (shifted b a s (k+1)).permanent =
      ∑ i ∈ Finset.range (k+1), (b^i * a (s+(i+1))) * value b a (k-i) := by
  induction k generalizing s with
  | zero =>
    rw [expand]
    simp [Matrix.permanent_isEmpty, shifted, value_zero]
  | succ k ih =>
    rw [step, ih (s+1), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', Nat.add_comm]
    apply congrArg₂ Nat.add
    · simp
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.succ_sub_succ_eq_sub, pow_succ', show s+1+(i+1) = s+(i+1+1) by omega]
      simp only [Nat.mul_assoc]

theorem value_succ (b : ℕ) (a : ℕ → ℕ) (k : ℕ) :
    value b a (k+1) = ∑ i ∈ Finset.range (k+1), (b^i * a (i+1)) * value b a (k-i) := by
  simpa only [shift_zero, Nat.zero_add, value] using shifted_sum b a k 0

end HT
