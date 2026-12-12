/-
A shorter recurrence for A137644, with a free rational weight.
Its four coefficients have degree at most three in n.
-/
import A137644Core
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Mathar.A137644
open BinomialSupport Finset

def c₀ (v n : ℚ) := -n*(n-1)*(v+4)*((54+16*v)*n-(87+26*v))

def c₁ (v n : ℚ) := (n-1) * (
  546 - 1368*n + 648*n^2 + (1032 - 2688*n + 1272*n^2)*v +
  (434 - 1136*n + 536*n^2)*v^2 + (52 - 136*n + 64*n^2)*v^3)

def c₂ (v n : ℚ) :=
  942 - 2676*n + 2340*n^2 - 648*n^3 +
  (-282 + 936*n - 864*n^2 + 240*n^3)*v +
  (-172 + 520*n - 464*n^2 + 128*n^3)*v^2

def c₃ (v n : ℚ) := (n-2)*(2*n-3)*((108*n-66)+(32*n-20)*v)

def p₀ (v n : ℚ) :=
  -1392 + 4797*n - 4779*n^2 + 1458*n^3 +
  (-764 + 2520*n - 2310*n^2 + 648*n^3)*v +
  (-104 + 324*n - 264*n^2 + 64*n^3)*v^2

def p₁ (v n : ℚ) :=
  -1878 + 5862*n - 5265*n^2 + 1458*n^3 +
  (-1252 + 3920*n - 3342*n^2 + 864*n^3)*v +
  (-208 + 648*n - 528*n^2 + 128*n^3)*v^2

def p₂ (v n : ℚ) :=
  615 - 1161*n + 486*n^2 + (356 - 802*n + 360*n^2)*v + (52 - 136*n + 64*n^2)*v^2

def p₃ (v n : ℚ) := -87 + 54*n + (-26 + 16*n)*v

def weightedCert (v n k : ℚ) :=
  n*(n-1)*((n-2)*p₀ v n + p₁ v n*k + p₂ v n*k^2 + p₃ v n*k^3)

set_option maxHeartbeats 4000000 in
theorem weighted_identity (v n k : ℚ) :
    c₀ v n * factor 3 0 n k + c₁ v n * factor 3 1 n k +
    c₂ v n * factor 3 2 n k + c₃ v n * factor 3 3 n k =
    v*leave 3 n k*weightedCert v n (k+1) - enter k*weightedCert v n k := by
  unfold c₀ c₁ c₂ c₃ weightedCert p₀ p₁ p₂ p₃ factor leave enter
  norm_num [down]
  ring

theorem weighted_recurrence (v : ℚ) (n : ℕ) (hn : 3≤n) :
    c₀ v n * weighted v n + c₁ v n * weighted v (n-1) +
    c₂ v n * weighted v (n-2) + c₃ v n * weighted v (n-3) = 0 := by
  rw [show weighted v n=weighted v (n-0) by rfl,
    sum_factor v hn (by decide : 0≤3),sum_factor v hn (by decide : 1≤3),
    sum_factor v hn (by decide : 2≤3),sum_factor v hn (by decide : 3≤3)]
  simp only [mul_sum,← sum_add_distrib]
  rw [← telescope v hn (weightedCert v n)]
  apply sum_congr rfl
  intro k _
  rw [← weighted_identity]
  ring

theorem weighted_leading_ne_zero (v : ℚ) (hv : 0≤v) (n : ℕ) (hn : 3≤n) :
    c₀ v n ≠ 0 := by
  have h : (3:ℚ)≤n := by exact_mod_cast hn
  have h₀ : (0:ℚ)<n := by linarith
  have h₁ : (0:ℚ)<n-1 := by linarith
  have h₂ : (0:ℚ)<v+4 := by linarith
  have h₃ : (0:ℚ)<(54+16*v)*n-(87+26*v) := by
    nlinarith [mul_nonneg hv (sub_nonneg.mpr h)]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h₀.ne') h₁.ne') h₂.ne') h₃.ne'

/-- Order three for the original unweighted sequence. -/
theorem shorter_recurrence (n : ℕ) (hn : 3≤n) :
    c₀ 1 n * a n + c₁ 1 n * a (n-1) + c₂ 1 n * a (n-2) + c₃ 1 n * a (n-3) = 0 := by
  simpa only [weighted_one] using weighted_recurrence 1 n hn

end Mathar.A137644
