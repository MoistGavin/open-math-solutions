/-
OEIS A401675. The fraction of earlier points visible from the current
point tends to 6/π². The finite estimate applies to each spiral index.
-/
import SpiralDensity
import SpiralError
import Mathlib.NumberTheory.Harmonic.Bounds

set_option autoImplicit false
namespace EisensteinSpiral
open Finset ArithmeticFunction Filter Real
open scoped ArithmeticFunction.Moebius Topology

theorem sieve_error {n : ℕ} (hn : 0 < n) :
    |(count n : ℝ) - n * mass (2*level n)| ≤
      (level n : ℝ) * (18 * (harmonic (2*level n) : ℝ) + 26) := by
  have e : (count n : ℝ) =
      ∑ d ∈ Icc 1 (2*level n), (μ d : ℝ) * residueCount d n := by
    exact_mod_cast exact_formula n
  rw [e,mass,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ d ∈ Icc 1 (2*level n), (18*(level n:ℝ) * (d:ℝ)⁻¹ + 13) := by
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro d hd
      have h : 0 < d := (mem_Icc.mp hd).1
      have eq : (μ d:ℝ)*residueCount d n - n*weight d =
          (μ d:ℝ)*(residueCount d n - n/(d:ℝ)^2) := by
        unfold weight
        ring
      rw [eq,abs_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (abs_mu d) (abs_nonneg _))
      rw [one_mul,mul_assoc,← div_eq_mul_inv]
      exact residue_error h hn
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_const,Nat.card_Icc,Nat.add_sub_cancel,
        nsmul_eq_mul,harmonic_eq_sum_Icc]
      push_cast
      ring

theorem scaled_tail {n : ℕ} (hn : 0 < n) :
    |(n:ℝ)*mass (2*level n) - n*(6/π^2)| ≤ 3*(level n:ℝ) := by
  have hp := level_pos hn
  have hr : (1:ℝ) ≤ level n := by exact_mod_cast hp
  have hu : (n:ℝ) ≤ 3*(level n:ℝ)*((level n:ℝ)+1) := by
    exact_mod_cast (show n ≤ 3*level n*(level n+1) from level_last n)
  rw [← mul_sub,abs_mul,abs_of_nonneg (show (0:ℝ) ≤ n by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (tail_bound (m:=2*level n) (by omega))
    (Nat.cast_nonneg n))
  push_cast
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith

/-- A discrepancy estimate at every index. Here r = level n is the
current ring, with 3r(r−1) < n ≤ 3r(r+1) for n positive. -/
theorem discrepancy (n : ℕ) :
    |(count n : ℝ) - n*(6/π^2)| ≤
      (level n:ℝ) * (47 + 18 * log (2*(level n:ℝ))) := by
  by_cases e : n = 0
  · simp [e,count]
  have hn := Nat.pos_of_ne_zero e
  have h := harmonic_le_one_add_log (2*level n)
  push_cast at h
  apply le_trans (abs_sub_le _ ((n:ℝ)*mass (2*level n)) _)
  apply le_trans (add_le_add (sieve_error hn) (scaled_tail hn))
  nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (level n))]

theorem level_square {n : ℕ} (hn : 0 < n) : (level n:ℝ)^2 ≤ n := by
  obtain ⟨r,j,rfl,hj⟩ := blocks hn
  rw [level_block _ _ hj]
  unfold last
  push_cast
  nlinarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) j]

theorem fraction_error {n : ℕ} (hn : 0 < n) :
    |(count n : ℝ)/n - 6/π^2| ≤
      (47 + 18*log (2*(level n:ℝ))) / level n := by
  have hr : (1:ℝ) ≤ level n := by exact_mod_cast level_pos hn
  have hr' : (0:ℝ) < level n := by linarith
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hl := log_nonneg (show (1:ℝ) ≤ 2*(level n:ℝ) by linarith)
  have hb : 0 ≤ 47 + 18*log (2*(level n:ℝ)) := by positivity
  rw [show (count n : ℝ)/n - 6/π^2 = ((count n:ℝ)-n*(6/π^2))/n by
    field_simp,abs_div,abs_of_pos hp]
  apply le_trans (div_le_div_of_nonneg_right (discrepancy n) hp.le)
  rw [div_le_div_iff₀ hp hr']
  nlinarith [mul_le_mul_of_nonneg_left (level_square hn) hb]

theorem level_limit : Tendsto level atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (last b + 1)] with n hn
  have := level_le_iff n b
  omega

theorem error_limit :
    Tendsto (fun n : ℕ => (47 + 18*log (2*(level n:ℝ))) / level n) atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ => (level n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp level_limit
  have hr₂ := hr.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  have hl : Tendsto (fun n : ℕ => log (2*(level n:ℝ))/(2*(level n:ℝ))) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr₂
  have hc : Tendsto (fun n : ℕ => 47/(level n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hr
  have h := hc.add (hl.const_mul 36)
  rw [mul_zero,add_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hp : (0:ℝ) < level n := by exact_mod_cast level_pos hn
  field_simp
  ring

/-- Karan Sharma's empirical limit on the Eisenstein spiral, OEIS A401675. -/
theorem a401675 : Tendsto (fun n : ℕ => (count n:ℝ)/n) atTop (𝓝 (6/π^2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_gt_atTop 0,error_limit.eventually (gt_mem_nhds hε)]
    with n hn he
  rw [Real.dist_eq]
  exact (fraction_error hn).trans_lt he

end EisensteinSpiral
