/-
Uniform error estimate for the number of earlier points congruent to
the present point. No averaging over the last side or ring is needed.
-/
import SpiralExact
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
namespace EisensteinSpiral
open Finset

theorem twice_choose_two (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k:ℝ)^2 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k+1).choose 2 = k + k.choose 2 by simpa using Nat.choose_succ_succ k 1]
    push_cast
    linarith

theorem hit_size {d : ℕ} (hd : 0 < d) (a : ℤ) (k : ℕ) :
    (hits d a k : ℝ) * d ≤ k + (d:ℝ) ∧
    (k:ℝ)+1 ≤ ((hits d a k : ℝ)+1)*d := by
  have h₀ : hits d a k*d ≤ k+delay d a := Nat.div_mul_le_self _ _
  have h₁ : k+delay d a < (hits d a k+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
  have h₂ := delay_lt hd a
  exact ⟨by exact_mod_cast (show hits d a k*d ≤ k+d by omega),
    by exact_mod_cast (show k+1 ≤ (hits d a k+1)*d by omega)⟩

theorem arc_bound {d : ℕ} (hd : 0 < d) (p : Point) (r j k : ℕ) :
    (arc p d r j k : ℝ) ≤ r / (d:ℝ) + 1 := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  unfold arc strip
  split
  · have hu := (hit_size hd (face p k).2 (min r (j-k*r))).1
    have hl : ((min r (j-k*r):ℕ):ℝ) ≤ r := by exact_mod_cast min_le_left _ _
    rw [← sub_le_iff_le_add,le_div_iff₀ hd']
    linarith
  · simp only [Nat.cast_zero]
    positivity

theorem sector_bound {d : ℕ} (hd : 0 < d) (p : Point) (r k : ℕ) :
    |(sector p d r k : ℝ) - (((r:ℝ)+1)/d)^2/2| ≤ 3*(((r:ℝ)+1)/d)/2 + 1 := by
  let a := (face p k).1
  let c := (hits d a r : ℝ)
  let x := ((r:ℝ)+1)/d
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have h₀ : 0 ≤ c := Nat.cast_nonneg _
  have hx : 0 ≤ x := by unfold x; positivity
  obtain ⟨h₁,h₂⟩ := hit_size hd a r
  have hc : c ≤ x+1 := by
    rw [← sub_le_iff_le_add,le_div_iff₀ hd']
    unfold c
    linarith
  have hdif : x ≤ c+1 := (div_le_iff₀ hd').mpr h₂
  have hu : c^2 - x^2 ≤ c+x := by
    nlinarith [mul_le_mul_of_nonneg_right hc (add_nonneg h₀ hx)]
  have hl : x^2 - c^2 ≤ c+x := by
    nlinarith [mul_le_mul_of_nonneg_right hdif (add_nonneg h₀ hx)]
  have hb : 2*((hits d a r).choose 2 : ℝ) = c^2 - c := twice_choose_two _
  change |(((hits d a r).choose 2 +
    if delay d a ≤ delay d (face p k).2 then hits d a r else 0 : ℕ) : ℝ) - x^2/2| ≤
      3*x/2+1
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> unfold c at * <;>
    linarith

theorem pair_bound {d : ℕ} (hd : 0 < d) (p : Point) (r j k : ℕ) :
    |(sector p d r k : ℝ) - (((r:ℝ)+1)/d)^2/2 + arc p d (r+1) j k| ≤
      5*(((r:ℝ)+1)/d)/2 + 2 := by
  apply le_trans (abs_add_le _ _)
  rw [abs_of_nonneg (show (0:ℝ) ≤ arc p d (r+1) j k by positivity)]
  have h := arc_bound hd p (r+1) j k
  push_cast at h
  linarith [sector_bound hd p r k]

theorem disk_error {d : ℕ} (hd : 0 < d) (p : Point) (r j : ℕ) :
    |(disk p d r : ℝ) + partialRing p d (r+1) j - 3*(((r:ℝ)+1)/d)^2| ≤
      15*(((r:ℝ)+1)/d) + 13 := by
  let x := ((r:ℝ)+1)/d
  let f (k : ℕ) := (sector p d r k : ℝ) - x^2/2 + arc p d (r+1) j k
  have e : (disk p d r : ℝ) + partialRing p d (r+1) j - 3*x^2 =
      (mark d p (0,0) : ℝ) + ∑ k ∈ range 6, f k := by
    simp only [disk,partialRing,Nat.cast_add,Nat.cast_sum,f,sum_add_distrib,
      sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    norm_num
    ring
  have hm : |(mark d p (0,0) : ℝ)| ≤ 1 := by
    unfold mark
    split <;> norm_num
  have hsum : |∑ k ∈ range 6, f k| ≤ ∑ _ ∈ range 6, (5*x/2+2) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => pair_bound hd p r j k)
  rw [e]
  apply le_trans (abs_add_le _ _)
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  norm_num at hsum
  change _ ≤ 15*x+13
  linarith

theorem level_interval {n : ℕ} (hn : 0 < n) :
    |3*(level n : ℝ)^2 - n| ≤ 3*(level n : ℝ) := by
  obtain ⟨r,j,rfl,hj⟩ := blocks hn
  rw [level_block _ _ hj]
  have h : (j:ℝ)+1 ≤ 6*((r:ℝ)+1) := by exact_mod_cast (show j+1 ≤ 6*(r+1) from hj)
  unfold last
  push_cast
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) j]

theorem area_error {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    |3*((level n : ℝ)/d)^2 - n/(d:ℝ)^2| ≤ 3*((level n : ℝ)/d) := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  rw [div_pow,← mul_div_assoc,← sub_div,abs_div,abs_of_nonneg (sq_nonneg (d:ℝ)),
    ← mul_div_assoc]
  exact (div_le_div_of_nonneg_right (level_interval hn) (sq_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith))

theorem residue_error {d n : ℕ} (hd : 0 < d) (hn : 0 < n) :
    |(residueCount d n : ℝ) - n/(d:ℝ)^2| ≤ 18*((level n : ℝ)/d) + 13 := by
  have body : |(residueCount d n : ℝ) - 3*((level n : ℝ)/d)^2| ≤
      15*((level n : ℝ)/d) + 13 := by
    rw [residueCount,if_neg hn.ne',Nat.cast_add]
    obtain ⟨r,j,rfl,hj⟩ := blocks hn
    rw [level_block _ _ hj,slot_block _ _ hj,Nat.add_sub_cancel,Nat.add_sub_cancel]
    push_cast
    exact disk_error hd _ r j
  apply le_trans (abs_sub_le _ (3*((level n : ℝ)/d)^2) _)
  linarith [area_error hd hn]

end EisensteinSpiral
