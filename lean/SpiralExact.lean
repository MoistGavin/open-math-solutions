/-
A formula for the original visibility count. Its d-th summand uses
only one central test, six triangles and at most six partial arcs.
-/
import SpiralArcs
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

set_option autoImplicit false
namespace EisensteinSpiral
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def sameClass (p : Point) (d n : ℕ) :=
  ∑ m ∈ range n, mark d p (point m)

def residueCount (d n : ℕ) :=
  if n = 0 then 0 else
    disk (point n) d (level n-1) + partialRing (point n) d (level n) (slot n-1)

theorem sameClass_step (p : Point) (d n : ℕ) :
    sameClass p d (n+1) = sameClass p d n + mark d p (point n) :=
  sum_range_succ _ _

theorem sameClass_arc (p : Point) {d : ℕ} (hd : 0 < d) {r j : ℕ}
    (hj : j ≤ 6*(r+1)) :
    sameClass p d (last r + 1 + j) =
      sameClass p d (last r + 1) + partialRing p d (r+1) j := by
  induction j with
  | zero => simp [prefix_zero hd]
  | succ j ih =>
    rw [← add_assoc,sameClass_step,ih (by omega),point_block r j hj,
      prefix_succ hd _ _ _ hj,add_assoc]

theorem sameClass_disk (p : Point) {d : ℕ} (hd : 0 < d) (r : ℕ) :
    sameClass p d (last r + 1) = disk p d r := by
  induction r with
  | zero => simp [last,sameClass,disk_zero hd]
  | succ r ih =>
    rw [last_succ,add_right_comm (last r),sameClass_arc p hd (le_refl _),ih,disk_succ hd]

theorem sameClass_eq {d : ℕ} (hd : 0 < d) (n : ℕ) :
    sameClass (point n) d n = residueCount d n := by
  by_cases hn : n = 0
  · simp [hn,sameClass,residueCount]
  rw [residueCount,if_neg hn]
  obtain ⟨r,j,rfl,hj⟩ := blocks (Nat.pos_of_ne_zero hn)
  rw [sameClass_arc _ hd hj.le,sameClass_disk _ hd,level_block _ _ hj,slot_block _ _ hj,
    Nat.add_sub_cancel,Nat.add_sub_cancel]

theorem mu_divisors (n : ℕ) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta]
  exact ArithmeticFunction.one_apply

theorem sieve_point {n m : ℕ} (hm : m < n) :
    (∑ d ∈ Icc 1 (2*level n), μ d * (mark d (point n) (point m) : ℤ)) =
      if gap (point n) (point m) = 1 then 1 else 0 := by
  have hp := gap_pos hm
  have hb := gap_bound hm
  have he :
      (Icc 1 (2*level n)).filter (fun d => d ∣ gap (point n) (point m)) =
      (gap (point n) (point m)).divisors := by
    ext d
    simp only [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hp,(Nat.le_of_dvd hp h.1).trans hb⟩,h.1⟩⟩
  rw [← mu_divisors,← he,sum_filter]
  simp [mark,mul_ite]

/-- Arithmetic formula for A401675 valid at every index, including zero. -/
theorem exact_formula (n : ℕ) :
    (count n : ℤ) = ∑ d ∈ Icc 1 (2*level n), μ d * (residueCount d n : ℤ) := by
  calc
    _ = ∑ m ∈ range n, if gap (point n) (point m) = 1 then (1:ℤ) else 0 := by
      rw [count,← sum_filter]
      simp
    _ = ∑ m ∈ range n, ∑ d ∈ Icc 1 (2*level n), μ d * (mark d (point n) (point m) : ℤ) :=
      sum_congr rfl fun _ hm => (sieve_point (mem_range.mp hm)).symm
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← mul_sum,← sameClass_eq (mem_Icc.mp hd).1]
      simp [sameClass]

end EisensteinSpiral
