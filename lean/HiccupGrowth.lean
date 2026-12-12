/-
Sharp asymptotics for the two growth observations in Benoit Cloitre's
OEIS A403092. Both limits refer to the actual recursively generated sequence.
The unbounded-run consequence was announced by Cloitre, Fokkink, Joshi
and Rust in arXiv:2612.07657, Example "clock", December 2026.
-/
import HiccupEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace Hiccup

open Filter Topology

def scale (n : ℕ) := if h : 71 ≤ n then (estimates h).choose else 8

theorem valid_scale {n : ℕ} (hn : 71 ≤ n) : Estimates n (scale n) := by
  rw [scale,dif_pos hn]
  exact (estimates hn).choose_spec

theorem scale_pos (n : ℕ) : 0 < (scale n : ℝ) := by
  have h : 8 ≤ scale n := by
    by_cases hn : 71 ≤ n
    · exact (valid_scale hn).positive
    · simp [scale,hn]
  exact_mod_cast (show 0 < scale n by omega)

theorem scale_grows : Tendsto scale atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop 71, eventually_gt_atTop (b^3 + 50*b^2)] with n hn h
  by_contra! bad
  have h3 := Nat.pow_le_pow_left bad.le 3
  have h2 := Nat.pow_le_pow_left bad.le 2
  have := (valid_scale hn).index_hi
  omega

private theorem squeeze (f : ℕ → ℝ) (c l r : ℝ)
    (lower : ∀ n, 71 ≤ n → c - l / scale n ≤ f n)
    (upper : ∀ n, 71 ≤ n → f n ≤ c + r / scale n) :
    Tendsto f atTop (𝓝 c) := by
  have h : Tendsto (fun n => (scale n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp scale_grows
  have bottom : Tendsto (fun n => c-l/scale n) atTop (𝓝 c) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x:=c)).sub (h.const_div_atTop l)
  have top : Tendsto (fun n => c+r/scale n) atTop (𝓝 c) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x:=c)).add (h.const_div_atTop r)
  exact bottom.squeeze' top ((eventually_ge_atTop 71).mono lower)
    ((eventually_ge_atTop 71).mono upper)

theorem index_limit :
    Tendsto (fun n : ℕ => (n:ℝ) / (scale n:ℝ)^3) atTop (𝓝 (1/12)) := by
  apply squeeze _ _ 1 5
  · intro n hn
    have h : (scale n:ℝ)^3 ≤ 12*n + 8*(scale n:ℝ)^2 := by
      exact_mod_cast (valid_scale hn).index_lo
    have hd := scale_pos n
    field_simp
    nlinarith only [h,sq_nonneg (scale n:ℝ)]
  · intro n hn
    have h : 12*(n:ℝ) ≤ (scale n:ℝ)^3 + 50*(scale n:ℝ)^2 := by
      exact_mod_cast (valid_scale hn).index_hi
    have hd := scale_pos n
    field_simp
    nlinarith only [h,sq_nonneg (scale n:ℝ)]

theorem difference_limit :
    Tendsto (fun n => ((a n - n : ℕ) : ℝ) / (scale n:ℝ)^2) atTop (𝓝 (1/4)) := by
  apply squeeze _ _ 2 4
  · intro n hn
    have h : (scale n:ℝ)^2 ≤ 4*((a n - n : ℕ) : ℝ) + 8*(scale n:ℝ) := by
      exact_mod_cast (valid_scale hn).diff_lo
    have hd := scale_pos n
    field_simp
    linarith only [h]
  · intro n hn
    have h : 4*((a n - n : ℕ) : ℝ) ≤ (scale n:ℝ)^2 + 16*(scale n:ℝ) := by
      exact_mod_cast (valid_scale hn).diff_hi
    have hd := scale_pos n
    field_simp
    linarith only [h]

theorem run_limit :
    Tendsto (fun n => (longest n:ℝ) / (scale n:ℝ)) atTop (𝓝 1) := by
  apply squeeze _ _ 9 65
  · intro n hn
    have h : (scale n:ℝ) ≤ (longest n:ℝ) + 9 := by exact_mod_cast (valid_scale hn).run_lo
    have hd := scale_pos n
    field_simp
    linarith only [h]
  · intro n hn
    have h : (longest n:ℝ) ≤ (scale n:ℝ) + 65 := by exact_mod_cast (valid_scale hn).run_hi
    have hd := scale_pos n
    field_simp
    linarith only [h]

/-- The cube of the excess is asymptotic to nine fourths of the squared index. -/
theorem excess_cube :
    Tendsto (fun n => ((a n - n : ℕ) : ℝ)^3 / (n:ℝ)^2) atTop (𝓝 (9/4)) := by
  have h := (difference_limit.pow 3).div (index_limit.pow 2) (by norm_num)
  rw [show (1/4:ℝ)^3 / (1/12)^2 = 9/4 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd := scale_pos n
  change (((a n - n:ℕ):ℝ) / (scale n:ℝ)^2)^3 / ((n:ℝ) / (scale n:ℝ)^3)^2 = _
  field_simp

/-- The cube of the longest run of unit gaps is asymptotic to twelve times the index. -/
theorem longest_cube :
    Tendsto (fun n => (longest n:ℝ)^3 / (n:ℝ)) atTop (𝓝 12) := by
  have h := (run_limit.pow 3).div index_limit (by norm_num)
  rw [show (1:ℝ)^3 / (1/12) = 12 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd := scale_pos n
  change ((longest n:ℝ) / (scale n:ℝ))^3 / ((n:ℝ) / (scale n:ℝ)^3) = _
  field_simp

private theorem root_cube {x : ℝ} (hx : 0 ≤ x) : (x^3) ^ (1/3:ℝ) = x := by
  rw [← Real.rpow_natCast_mul hx,show (↑(3:ℕ) : ℝ) * (1/3) = 1 by norm_num,Real.rpow_one]

/-- The exact leading constant for the excess in OEIS A403092. -/
theorem excess_asymptotic :
    Tendsto (fun n => ((a n:ℝ) - n) / (n:ℝ)^(2/3:ℝ)) atTop (𝓝 ((9/4:ℝ)^(1/3:ℝ))) := by
  apply (excess_cube.rpow_const (p:=1/3) (.inr (by norm_num))).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ha := above hn
  rw [Real.div_rpow (by positivity) (by positivity),root_cube (by positivity),
    Nat.cast_sub (by omega),← Real.rpow_natCast_mul (by positivity),
    show (↑(2:ℕ) : ℝ) * (1/3) = 2/3 by norm_num]

/-- The exact leading constant for the longest unit-gap run in OEIS A403092. -/
theorem longest_asymptotic :
    Tendsto (fun n => (longest n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 ((12:ℝ)^(1/3:ℝ))) := by
  apply (longest_cube.rpow_const (p:=1/3) (.inr (by norm_num))).congr'
  apply Eventually.of_forall
  intro n
  dsimp only
  rw [Real.div_rpow (by positivity) (by positivity),root_cube (by positivity)]

theorem longest_grows : Tendsto longest atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop 71,scale_grows.eventually (eventually_ge_atTop (b+9))]
    with n hn hd
  have := (valid_scale hn).run_lo
  omega

/-- Independent consequence. Arbitrarily long runs are announced in arXiv:2612.07657. -/
theorem arbitrarily_long (k : ℕ) :
    ∃ i, 1 ≤ i ∧ ∀ u < k, a (i+u+1) = a (i+u)+1 := by
  obtain ⟨n,hn⟩ := (longest_grows.eventually (eventually_ge_atTop k)).exists
  obtain ⟨i,hi,_,hr⟩ := longest_spec n
  exact ⟨i,hi,fun u hu => hr u (hu.trans_le hn)⟩

end Hiccup
