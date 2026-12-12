import ParityRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A stable recurrence for sequences normalized by the central
binomial coefficient. The argument is elementary and works over the reals. -/
namespace IncCycles.Rates
open Filter Topology

noncomputable def b (m : ℕ) : ℝ := Nat.centralBinom m
noncomputable def rho (m : ℕ) := b m / b (m+1)

theorem b_pos (m : ℕ) : 0 < b m := by
  unfold b
  exact_mod_cast Nat.centralBinom_pos m

theorem rho_eq (m : ℕ) :
    rho m = ((m:ℝ)+1)/(2*(2*m+1)) := by
  rw [rho,div_eq_div_iff (b_pos _).ne' (by positivity),mul_comm (b m)]
  unfold b
  exact_mod_cast (Nat.succ_mul_centralBinom_succ m).symm

theorem rho_pos (m : ℕ) : 0 < rho m := div_pos (b_pos _) (b_pos _)

theorem rho_bound (m : ℕ) : rho m ≤ 1/2 := by
  rw [rho_eq,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem rho_lim : Tendsto rho atTop (𝓝 (1/4)) := by
  have h : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ 2*n by simp [two_mul]) tendsto_id
  have he := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp h
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).add he).div_const 4
  rw [add_zero] at ha
  refine ha.congr fun n => ?_
  simp only [Function.comp_apply,Nat.cast_mul,Nat.cast_ofNat,rho_eq]
  field_simp
  ring

/-- The error after M more steps is bounded by a geometric tail and
twice the maximum error in the forcing terms from that point onwards. -/
theorem stable {f g : ℕ → ℝ} {c : ℝ}
    (step : ∀ n, f (n+1) = rho n*f n+g n) (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto f atTop (𝓝 (4*c/3)) := by
  let L := 4*c/3
  have ht : Tendsto (fun n => rho n*L+g n) atTop (𝓝 L) := by
    have e : 1/4*L+c = L := by unfold L; ring
    have h := (rho_lim.mul_const L).add hg
    rw [e] at h
    exact h
  apply Metric.tendsto_atTop.mpr
  intro ε he
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp ht (ε/4) (by positivity)
  have bound (m : ℕ) : |f (N+m)-L| ≤ (1/2)^m * |f N-L| + ε/2 := by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      have hh := hN (N+m) (Nat.le_add_right _ _)
      rw [Real.dist_eq] at hh
      rw [← Nat.add_assoc,step,show rho (N+m)*f (N+m)+g (N+m)-L =
        rho (N+m)*(f (N+m)-L)+(rho (N+m)*L+g (N+m)-L) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_pos (rho_pos _),pow_succ]
      have a := mul_le_mul_of_nonneg_right (rho_bound (N+m)) (abs_nonneg (f (N+m)-L))
      linarith only [ih,hh,a]
  have small := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).mul_const |f N-L|
  rw [zero_mul] at small
  obtain ⟨M,hM⟩ := Metric.tendsto_atTop.mp small (ε/2) (by positivity)
  refine ⟨N+M,fun n hn => ?_⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hm := hM m (by omega)
  rw [Real.dist_eq,sub_zero] at hm
  rw [Real.dist_eq]
  exact (bound m).trans_lt (by linarith only [(abs_lt.mp hm).2])

end IncCycles.Rates
