/-
Proof of R. J. Mathar's recurrence, OEIS A137637, 11 December 2026.
A first-order recurrence for the error telescopes with a linear certificate.
Checking the error at n=5 completes the induction.
-/
import A137637Core

set_option autoImplicit false
namespace Mathar.A137637
open BinomialSupport Finset

def residual (n x₀ x₁ x₂ x₃ x₄ x₅ : ℚ) :=
  -(n+2)*(73*n-24)*x₀ + 2*(70*n^2+184*n+211)*x₁ + (1113*n^2+126*n+604)*x₂ +
  4*(456*n^2-525*n+122)*x₃ + 4*(310*n^2-696*n+291)*x₄ + 2*(79*n-63)*(2*n-5)*x₅

def err (n : ℕ) :=
  residual n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4)) (a (n-5))

def combined (n x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ) :=
  n * residual n x₀ x₁ x₂ x₃ x₄ x₅ +
  (n-2) * residual (n-1) x₁ x₂ x₃ x₄ x₅ x₆

def certificate (n k : ℚ) :=
  -1440 + 3272*n + 3648*n^2 + 124*n^3 + 24*n^4 +
  (-1148 + 2062*n + 3188*n^2 + 560*n^3)*k

set_option maxHeartbeats 2000000 in
theorem certificate_identity (n k : ℚ) :
    combined n (factor 2 6 0 n k) (factor 2 6 1 n k) (factor 2 6 2 n k)
        (factor 2 6 3 n k) (factor 2 6 4 n k) (factor 2 6 5 n k) (factor 2 6 6 n k) =
      leave 2 n k*certificate n (k+1) - enter 2 6 n k*certificate n k := by
  unfold combined residual factor leave enter certificate
  norm_num [down]
  ring

theorem combined_scale (n t x₀ x₁ x₂ x₃ x₄ x₅ x₆ : ℚ) :
    t * combined n x₀ x₁ x₂ x₃ x₄ x₅ x₆ =
      combined n (t*x₀) (t*x₁) (t*x₂) (t*x₃) (t*x₄) (t*x₅) (t*x₆) := by
  unfold combined residual
  ring

theorem combined_zero (n : ℕ) (hn : 6≤n) :
    combined n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4)) (a (n-5)) (a (n-6)) = 0 := by
  have h := telescope 2 6 n (certificate n)
  simp_rw [← certificate_identity,combined_scale] at h
  unfold a
  rw [show row 2 n=row 2 (n-0) by rfl,
    sum_factor 2 hn (by decide : 0≤6),sum_factor 2 hn (by decide : 1≤6),
    sum_factor 2 hn (by decide : 2≤6),sum_factor 2 hn (by decide : 3≤6),
    sum_factor 2 hn (by decide : 4≤6),sum_factor 2 hn (by decide : 5≤6),
    sum_factor 2 hn (by decide : 6≤6)]
  unfold combined residual at h ⊢
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

theorem err_step (n : ℕ) (hn : 6≤n) : n*err n + ((n:ℚ)-2)*err (n-1) = 0 := by
  have h := combined_zero n hn
  unfold combined at h
  unfold err
  rw [Nat.cast_sub (show 1≤n by omega),Nat.cast_one]
  simpa only [Nat.sub_sub] using h

theorem err_zero (n : ℕ) (hn : 5≤n) : err n=0 := by
  induction n,hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := err_step (n+1) (by omega)
    rw [Nat.add_sub_cancel,ih,mul_zero,add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

/-- Exact conjecture for every n ≥ 5, in the integers. -/
theorem recurrence (n : ℕ) (hn : 5≤n) :
    -((n:ℤ)+2)*(73*n-24)*a n + 2*(70*(n:ℤ)^2+184*n+211)*a (n-1) +
    (1113*(n:ℤ)^2+126*n+604)*a (n-2) + 4*(456*(n:ℤ)^2-525*n+122)*a (n-3) +
    4*(310*(n:ℤ)^2-696*n+291)*a (n-4) + 2*(79*n-63)*(2*n-5)*a (n-5) = 0 := by
  have h := err_zero n hn
  unfold err residual at h
  exact_mod_cast h

end Mathar.A137637
