/-
Ensure enough primes remain to fill either of the two choices of
exact support size. We use Mathlib's elementary Chebyshev estimate.
-/
import PrimeSupport
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace PrimeSupport
open Real

private theorem log_estimate (s : ℝ) (hs : 19 ≤ s) :
    log s ≤ (2 + s/8) * log 2 := by
  have hs' : 0 < s := by linarith
  have h2 : 1/2 ≤ log 2 := by
    have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
    rw [log_inv] at h
    linarith
  have h16 : log 16 = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, log_pow]
    norm_num
  have h := log_le_sub_one_of_pos (show 0 < s/16 by positivity)
  rw [log_div hs'.ne' (by norm_num), h16] at h
  nlinarith [mul_nonneg (show 0 ≤ s/8-2 by linarith) (sub_nonneg.mpr h2)]

private theorem log_square (s : ℝ) (hs : 19 ≤ s) :
    (4*s/3+14) * log (s*s) ≤ s*s*log 2 - log (s*s+1) := by
  have hs' : 0 < s := by linarith
  have hsq : log (s*s+1) ≤ log 2 + log (s*s) := by
    rw [← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    nlinarith
  have hpoly : (4*s/3+15) * (2*(2+s/8)) ≤ s*s-1 := by
    nlinarith [sq_nonneg (s-19)]
  have hmul : (4*s/3+15)*log (s*s) ≤ (s*s-1)*log 2 := by
    calc
      _ ≤ (4*s/3+15) * (2*(2+s/8)*log 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [log_mul hs'.ne' hs'.ne']
        linarith [log_estimate s hs]
      _ = (4*s/3+15) * (2*(2+s/8)) * log 2 := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hpoly (log_nonneg (by norm_num))
  linarith

theorem pi_linear {s : ℕ} (hs : 6 ≤ s) : 3 * s.primeCounting ≤ s + 9 := by
  have h := Nat.primeCounting_add_le (a := 6) (k := 6) (by decide) le_rfl (s-6)
  rw [show 6 + (s-6) = s by omega, show Nat.totient 6 = 2 by decide,
    show Nat.primeCounting 6 = 3 by decide] at h
  omega

theorem square_density {s : ℕ} (hs : 19 ≤ s) :
    4*s + 42 ≤ 3 * (s*s).primeCounting := by
  have hs' : (19:ℝ) ≤ s := by exact_mod_cast hs
  have hge := Chebyshev.pi_ge (s*s)
  rw [Nat.cast_mul] at hge
  have hpos : 0 < log ((s:ℝ)*s) := log_pos (by nlinarith)
  have h := ((le_div_iff₀ hpos).mpr (log_square s hs')).trans hge
  have hlt : 4 * (s : ℝ) + 42 ≤ 3 * ((s*s).primeCounting : ℝ) := by linarith
  exact_mod_cast hlt

theorem many_primes {s : ℕ} (hs : 19 ≤ s) :
    4 * s.primeCounting + 2 ≤ (s*s).primeCounting := by
  have h := square_density hs
  have hpi := pi_linear (s := s) (by omega)
  omega

set_option maxRecDepth 2000 in
theorem enough_primes {n : ℕ} (hn : 61 ≤ n) :
    4 * n.sqrt.primeCounting + 2 ≤ n.primeCounting := by
  have hsq := Nat.sqrt_le n
  by_cases h19 : 19 ≤ n.sqrt
  · exact (many_primes h19).trans (Nat.monotone_primeCounting hsq)
  by_cases h10 : n.sqrt ≤ 10
  · have htop := Nat.monotone_primeCounting h10
    have hbot := Nat.monotone_primeCounting hn
    have ht : Nat.primeCounting 10 = 4 := by decide
    have hb : Nat.primeCounting 61 = 18 := by decide
    omega
  have htop := Nat.monotone_primeCounting (show n.sqrt ≤ 18 by omega)
  have hbot := Nat.monotone_primeCounting
    ((Nat.mul_le_mul (show 11 ≤ n.sqrt by omega) (show 11 ≤ n.sqrt by omega)).trans hsq)
  have ht : Nat.primeCounting 18 = 7 := by decide
  have hb : Nat.primeCounting (11*11) = 30 := by decide
  omega

end PrimeSupport
