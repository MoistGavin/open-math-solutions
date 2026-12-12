/-
Proof of R. J. Mathar's recurrence, OEIS A137644, 11 December 2026.
The proof starts from the defining binomial sum.
-/
import A137644Core

set_option autoImplicit false
namespace Mathar.A137644
open BinomialSupport Finset

def residual (n x₀ x₁ x₂ x₃ x₄ : ℚ) :=
  45*n*(n-1)*x₀ - 2*(157*n-66)*(n-1)*x₁ + 12*(-3*n^2+21*n-26)*x₂ -
  2*(14*n+3)*(n-2)*x₃ - 4*(2*n-5)*(n-3)*x₄

def certificate (n k : ℚ) := n*(n-1) * (
    (3240 - 14790*n + 20383*n^2 - 12201*n^3 + 3333*n^4 - 341*n^5)
  + (-2490 + 12746*n - 14731*n^2 + 6228*n^3 - 881*n^4)*k
  + (1791 - 6215*n + 4682*n^2 - 982*n^3)*k^2
  + (-693 + 1468*n - 534*n^2)*k^3
  + (129 - 133*n)*k^4 - 9*k^5)

set_option maxHeartbeats 2000000 in
theorem certificate_identity (n k : ℚ) :
    residual n (factor 4 0 n k) (factor 4 1 n k) (factor 4 2 n k) (factor 4 3 n k)
        (factor 4 4 n k) =
      1*leave 4 n k*certificate n (k+1) - enter k*certificate n k := by
  unfold residual factor leave enter certificate
  norm_num [down]
  ring

theorem residual_scale (n t x₀ x₁ x₂ x₃ x₄ : ℚ) :
    t * residual n x₀ x₁ x₂ x₃ x₄ = residual n (t*x₀) (t*x₁) (t*x₂) (t*x₃) (t*x₄) := by
  unfold residual
  ring

theorem residual_zero (n : ℕ) (hn : 4≤n) :
    residual n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4)) = 0 := by
  have h := telescope 1 hn (certificate n)
  simp_rw [← certificate_identity,residual_scale] at h
  rw [← weighted_one,← weighted_one,← weighted_one,← weighted_one,← weighted_one,
    show weighted 1 n=weighted 1 (n-0) by rfl,
    sum_factor 1 hn (by decide : 0≤4),sum_factor 1 hn (by decide : 1≤4),
    sum_factor 1 hn (by decide : 2≤4),sum_factor 1 hn (by decide : 3≤4),
    sum_factor 1 hn (by decide : 4≤4)]
  unfold residual at h ⊢
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at h
  exact h

/-- Exact conjecture for every n ≥ 4, in the integers. -/
theorem recurrence (n : ℕ) (hn : 4≤n) :
    45*(n:ℤ)*(n-1)*a n - 2*(157*n-66)*(n-1)*a (n-1) + 12*(-3*(n:ℤ)^2+21*n-26)*a (n-2) -
    2*(14*n+3)*(n-2)*a (n-3) - 4*(2*n-5)*(n-3)*a (n-4) = 0 := by
  have h := residual_zero n hn
  unfold residual at h
  exact_mod_cast h

end Mathar.A137644
