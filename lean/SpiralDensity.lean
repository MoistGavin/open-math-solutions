/-
Möbius weights, the value at two of the Riemann zeta function,
and a telescoping bound for the truncated reciprocal.
-/
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section
namespace EisensteinSpiral
open Finset ArithmeticFunction Filter Real
open scoped ArithmeticFunction.Moebius LSeries.notation Topology

def weight (d : ℕ) := (μ d : ℝ)/(d:ℝ)^2

def mass (N : ℕ) := ∑ d ∈ Icc 1 N, weight d

theorem abs_mu (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem weight_sum : HasSum weight (6/π^2) := by
  have hh : 1 < (2:ℂ).re := by norm_num
  have h := LSeries_zeta_mul_Lseries_moebius hh
  rw [LSeries_zeta_eq_riemannZeta hh,riemannZeta_two] at h
  have he : LSeries ↗μ 2 = 6 / (π:ℂ)^2 := by
    have hp : (π:ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    rw [eq_div_iff (pow_ne_zero _ hp)]
    linear_combination 6 * h
  have hm := (LSeriesSummable_moebius_iff.mpr hh).LSeriesHasSum
  rw [he] at hm
  unfold LSeriesHasSum at hm
  apply Complex.hasSum_ofReal.mp
  convert! hm using 1
  · funext n
    simp only [weight,LSeries.term_of_ne_zero' (show (2:ℂ) ≠ 0 by norm_num),Complex.cpow_two]
    push_cast
    rfl
  · push_cast
    rfl

theorem mass_range (N : ℕ) : mass N = ∑ d ∈ range (N+1), weight d := by
  have he : Icc 1 N = (range (N+1)).erase 0 := by
    ext d
    simp only [mem_Icc,mem_erase,mem_range]
    omega
  rw [mass,he,← sum_erase_add _ weight (show 0 ∈ range (N+1) by simp)]
  simp [weight]

theorem mass_limit : Tendsto mass atTop (𝓝 (6/π^2)) := by
  simp_rw [show mass = fun n => ∑ d ∈ range (n+1), weight d by funext n; exact mass_range n]
  exact weight_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

theorem mass_succ (m : ℕ) : mass (m+1) = mass m + weight (m+1) := by
  rw [mass_range,mass_range,sum_range_succ]

theorem weight_bound {m : ℕ} (hm : 0 < m) :
    |weight (m+1)| ≤ 1/(m:ℝ) - 1/((m:ℝ)+1) := by
  have hp : (0:ℝ) < m := by exact_mod_cast hm
  rw [weight,abs_div,abs_of_nonneg (sq_nonneg ((↑(m+1:ℕ)):ℝ))]
  apply le_trans (div_le_div_of_nonneg_right (abs_mu _) (sq_nonneg _))
  push_cast
  field_simp
  linarith

theorem tail_interval {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    |mass n - mass m| ≤ 1/(m:ℝ) - 1/(n:ℝ) := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [mass_succ,add_comm,add_sub_assoc]
    apply le_trans (abs_add_le _ _)
    push_cast
    linarith [weight_bound (hm.trans_le hn)]

theorem tail_bound {m : ℕ} (hm : 0 < m) : |mass m - 6/π^2| ≤ 1/(m:ℝ) := by
  rw [abs_sub_comm]
  apply le_of_tendsto ((mass_limit.sub_const (mass m)).abs)
  filter_upwards [eventually_ge_atTop m] with n hn
  exact (tail_interval hm hn).trans (sub_le_self _ (by positivity))

end EisensteinSpiral
