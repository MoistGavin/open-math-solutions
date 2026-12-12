/-
A uniform order-five recurrence for every row of OEIS A137634.
Its leading coefficient is nonzero throughout d ≥ 0, n ≥ 5.
-/
import A137637Core

set_option autoImplicit false
namespace Mathar.A137637
open BinomialSupport Finset

def rowResidual (t m x₀ x₁ x₂ x₃ x₄ x₅ : ℚ) :=
  -(t-1)*m*x₀ +
  (2*(t^3-1)-6*t*m)*x₁ +
  (6*t^3-12*t^2+10*t+8-9*(t+1)*m)*x₂ +
  (6*t^3-36*t^2+38*t+52)*x₃ +
  (4*t^3-32*t^2+44*t+68)*x₄ +
  (t+1)*(t-4)*(t-7)*x₅

def multiplier (t : ℚ) := (t+2)*(t+1)*(t-1)

set_option maxHeartbeats 4000000 in
theorem row_identity (d : ℕ) (n k : ℚ) :
    rowResidual (2*n+d) (n*(n+d)) (factor d 5 0 n k) (factor d 5 1 n k)
      (factor d 5 2 n k) (factor d 5 3 n k) (factor d 5 4 n k) (factor d 5 5 n k) =
    leave d n k * multiplier (2*n+d) - enter d 5 n k * multiplier (2*n+d) := by
  unfold rowResidual factor leave enter multiplier
  norm_num [down]
  ring

theorem row_scale (t m b x₀ x₁ x₂ x₃ x₄ x₅ : ℚ) :
    b * rowResidual t m x₀ x₁ x₂ x₃ x₄ x₅ =
      rowResidual t m (b*x₀) (b*x₁) (b*x₂) (b*x₃) (b*x₄) (b*x₅) := by
  unfold rowResidual
  ring

/-- The same coefficients in t=2n+d and m=n(n+d) work for every row d. -/
theorem row_recurrence (d n : ℕ) (hn : 5≤n) :
    rowResidual (2*(n:ℚ)+d) ((n:ℚ)*(n+d)) (row d n) (row d (n-1)) (row d (n-2))
      (row d (n-3)) (row d (n-4)) (row d (n-5)) = 0 := by
  have h := telescope d 5 n (fun _ => multiplier (2*(n:ℚ)+d))
  simp_rw [← row_identity,row_scale] at h
  rw [show row d n=row d (n-0) by rfl,
    sum_factor d hn (by decide : 0≤5),sum_factor d hn (by decide : 1≤5),
    sum_factor d hn (by decide : 2≤5),sum_factor d hn (by decide : 3≤5),
    sum_factor d hn (by decide : 4≤5),sum_factor d hn (by decide : 5≤5)]
  unfold rowResidual at h ⊢
  simp only [sum_add_distrib,← mul_sum] at h
  exact h

theorem row_leading_ne_zero (d n : ℕ) (hn : 5≤n) :
    -((2*(n:ℚ)+d)-1)*((n:ℚ)*(n+d)) ≠ 0 := by
  have h1 : 1 < 2*(n:ℚ)+d := by exact_mod_cast (show 1<2*n+d by omega)
  have h2 : (0:ℚ) < n := by exact_mod_cast (show 0<n by omega)
  have h3 : (0:ℚ) < n+d := by exact_mod_cast (show 0<n+d by omega)
  exact mul_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr h1.ne')) (mul_ne_zero h2.ne' h3.ne')

end Mathar.A137637
