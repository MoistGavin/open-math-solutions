import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! Coefficientwise summation of sequences of combinatorial components. -/
namespace IncCycles.Series
open PowerSeries Finset
abbrev PS := PowerSeries ℤ

/-- A geometric sum, truncated at each degree. Its argument will always
have zero constant coefficient in the lemmas using this definition. -/
noncomputable def seq (t : PS) : PS :=
  PowerSeries.mk fun n => coeff n (∑ i ∈ range (n+1), t^i)

theorem vanish {t : PS} (ht : constantCoeff t = 0) {n k : ℕ} (h : n < k) :
    coeff n (t^k) = 0 :=
  X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) k) n h

theorem seq_trunc {t : PS} (ht : constantCoeff t = 0) {n k : ℕ} (h : n ≤ k) :
    coeff n (seq t) = coeff n (∑ i ∈ range (k+1), t^i) := by
  rw [seq,coeff_mk,map_sum,map_sum]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  rw [mem_range] at hi
  exact vanish ht (by omega)

theorem mul_seq_trunc (a : PS) {t : PS} (ht : constantCoeff t = 0) (n : ℕ) :
    coeff n (a * seq t) = coeff n (a * ∑ i ∈ range (n+1), t^i) := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_antidiagonal] at hi
  rw [seq_trunc ht (show i.2 ≤ n by omega)]

theorem seq_coeff (a : PS) {t : PS} (ht : constantCoeff t = 0) (n : ℕ) :
    coeff n (a * seq t) = ∑ i ∈ range (n+1), coeff n (a * t^i) := by
  rw [mul_seq_trunc a ht n,mul_sum,map_sum]

theorem seq_cancel {t : PS} (ht : constantCoeff t = 0) :
    (1-t)*seq t = 1 := by
  ext n
  rw [mul_seq_trunc _ ht n,mul_neg_geom_sum,map_sub,vanish ht (Nat.lt_succ_self n),sub_zero]

theorem seq_eq {t a : PS} (ht : constantCoeff t = 0) (h : (1-t)*a = 1) :
    seq t = a := by
  calc
    _ = ((1-t)*a)*seq t := by rw [h,one_mul]
    _ = ((1-t)*seq t)*a := by ring
    _ = a := by rw [seq_cancel ht,one_mul]

/-- A transfer rule for equations of the form (1-r) S = A. -/
theorem resolve {s a r : PS} (h : (1-r)*s = a) (hr : constantCoeff r = 0) :
    s = a * seq r := by
  rw [← h,mul_right_comm,seq_cancel hr,one_mul]

theorem finite_seq {r : PS} (hr : constantCoeff r = 0) (k : ℕ) :
    seq r = (∑ i ∈ range k, r^i) + r^k * seq r := by
  have e := congrArg (fun f => f * seq r) (geom_sum_mul_neg r k)
  rw [mul_assoc,seq_cancel hr,mul_one,sub_mul,one_mul] at e
  rw [e, sub_add_cancel]

end IncCycles.Series
