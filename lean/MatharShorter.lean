/-
Shorter integer recurrences for A137644 and A137637.
Each saves one prior term at the price of higher-degree coefficients.
-/
import A137644Weighted
import A137644Proof
import A137637Proof
import A137634Rows

set_option autoImplicit false
namespace Mathar

theorem A137644.order_three (n : ℕ) (hn : 3≤n) :
    -5*(n:ℤ)*(n-1)*(70*n-113)*A137644.a n +
    24*(n-1)*(105*n^2-222*n+86)*A137644.a (n-1) +
    4*(n-1)*(-70*n^2+183*n-122)*A137644.a (n-2) +
    2*(n-2)*(2*n-3)*(70*n-43)*A137644.a (n-3) = 0 := by
  have h := A137644.shorter_recurrence n hn
  have hr :
      -5*(n:ℚ)*(n-1)*(70*n-113)*A137644.a n +
      24*(n-1)*(105*n^2-222*n+86)*A137644.a (n-1) +
      4*(n-1)*(-70*n^2+183*n-122)*A137644.a (n-2) +
      2*(n-2)*(2*n-3)*(70*n-43)*A137644.a (n-3) = 0 := by
    rw [← h]
    unfold A137644.c₀ A137644.c₁ A137644.c₂ A137644.c₃
    ring
  exact_mod_cast hr

namespace A137637

def compact (n x₀ x₁ x₂ x₃ x₄ : ℚ) :=
  -(n+2)*(n^3-6*n^2+15*n-6)*x₀ +
  (3*n^4-15*n^3+29*n^2+23*n+32)*x₁ +
  (12*n^4-54*n^3+86*n^2+92*n+4)*x₂ +
  (12*n^4-54*n^3+102*n^2+2*n-46)*x₃ +
  2*(2*n-3)*(n^3-3*n^2+6*n+4)*x₄

theorem eliminate (n x₀ x₁ x₂ x₃ x₄ x₅ : ℚ) :
    24 * compact n x₀ x₁ x₂ x₃ x₄ =
      2*(79*n-63) * rowResidual (2*n+2) (n*(n+2)) x₀ x₁ x₂ x₃ x₄ x₅ -
      (2*n+3)*(2*n-2) * residual n x₀ x₁ x₂ x₃ x₄ x₅ := by
  unfold compact rowResidual residual
  ring

theorem compact_zero (n : ℕ) (hn : 4≤n) :
    compact n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4)) = 0 := by
  by_cases h : n=4
  · subst n
    decide +kernel
  have hr := row_recurrence 2 n (by omega)
  norm_num only [Nat.cast_ofNat] at hr
  have h' := eliminate n (a n) (a (n-1)) (a (n-2)) (a (n-3)) (a (n-4)) (a (n-5))
  have he := err_zero n (by omega)
  unfold err at he
  rw [he,mul_zero,sub_zero] at h'
  unfold a at h' ⊢
  rw [hr,mul_zero] at h'
  exact (mul_eq_zero.mp h').resolve_left (by norm_num)

theorem order_four (n : ℕ) (hn : 4≤n) :
    -((n:ℤ)+2)*(n^3-6*n^2+15*n-6)*a n +
    (3*n^4-15*n^3+29*n^2+23*n+32)*a (n-1) +
    (12*n^4-54*n^3+86*n^2+92*n+4)*a (n-2) +
    (12*n^4-54*n^3+102*n^2+2*n-46)*a (n-3) +
    2*(2*n-3)*(n^3-3*n^2+6*n+4)*a (n-4) = 0 := by
  have h := compact_zero n hn
  unfold compact at h
  exact_mod_cast h

end A137637
end Mathar
