import SeriesTools
import Mathlib.Data.Nat.Choose.Basic

/-! Truncated coefficient expansions for sequences and interleavings. -/
namespace IncCycles.Series
open Finset PowerSeries

theorem mul_vanish (a : PS) {t : PS} (ht : constantCoeff t = 0) {n k : ℕ} (h : n < k) :
    coeff n (a*t^k) = 0 :=
  X_pow_dvd_iff.mp (dvd_mul_of_dvd_right
    (pow_dvd_pow_of_dvd (X_dvd_iff.mpr ht) k) a) n h

private theorem partial_sum (F : ℕ → ℤ) (j n : ℕ) (h : F (n+1) = 0) :
    (∑ i ∈ range (n+1), ((j+i).choose j : ℤ)*F i) =
    ∑ i ∈ range (n+1), ((j+1+i).choose (j+1) : ℤ)*(F i - F (i+1)) := by
  let f := fun i => ((j+i).choose (j+1) : ℤ) * F i
  have eq : ∑ i ∈ range (n+1), (f i - f (i+1)) = 0 := by
    rw [sum_range_sub']
    simp [f,h]
  symm
  apply sub_eq_zero.mp
  rw [← eq,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [show j+1+i=j+i+1 by omega,show j+(i+1)=j+i+1 by omega,
    Nat.choose_succ_succ',Nat.cast_add]
  ring

/-- Negative binomial expansion with an arbitrary series as a multiplier. -/
theorem seq_power (a : PS) {t : PS} (ht : constantCoeff t = 0) (j n : ℕ) :
    coeff n (a * seq t^(j+1)) =
    ∑ i ∈ range (n+1), ((j+i).choose j : ℤ)*coeff n (a*t^i) := by
  induction j generalizing a with
  | zero =>
    rw [pow_one,seq_coeff _ ht]
    simp
  | succ j ih =>
    rw [pow_succ' _ (j+1),← mul_assoc,ih,
      partial_sum (fun i => coeff n (a * seq t * t^i)) j n (mul_vanish _ ht (by omega))]
    refine sum_congr rfl fun i _ => ?_
    rw [← map_sub,pow_succ]
    have e : a * seq t * t^i - a * seq t * (t^i*t) = a*t^i := by
      calc
        _ = a*t^i*((1-t)*seq t) := by ring
        _ = _ := by rw [seq_cancel ht,mul_one]
    rw [e]

theorem seq_power_right (a : PS) {t : PS} (ht : constantCoeff t = 0) (j n : ℕ) :
    coeff n (a * seq t^(j+1)) =
    ∑ i ∈ range (n+1), ((j+i).choose i : ℤ)*coeff n (a*t^i) := by
  rw [seq_power _ ht]
  exact sum_congr rfl fun i _ => by rw [Nat.choose_symm_of_eq_add (rfl : j+i=j+i)]

/-- The two indices vary independently, including both empty lists. -/
theorem weave (a : PS) {u v : PS} (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) (n : ℕ) :
    coeff n (a*seq (u+v)) =
    ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ((i+j).choose i : ℤ)*coeff n (a*u^i*v^j) := by
  have h : constantCoeff (u*seq v) = 0 := by rw [map_mul,hu,zero_mul]
  have e : seq (u+v) = seq v * seq (u*seq v) := by
    apply seq_eq (by rw [map_add,hu,hv,zero_add])
    rw [← mul_assoc,show (1-(u+v))*seq v=(1-v)*seq v-u*seq v by ring,
      seq_cancel hv,seq_cancel h]
  rw [e,← mul_assoc,seq_coeff _ h]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow,show a * seq v * (u^i * seq v^i) = a*u^i * seq v^(i+1) by
    rw [pow_succ]; ring,seq_power _ hv]
end IncCycles.Series
