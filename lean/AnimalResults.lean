/-
The unique series with constant term 1, its coefficients, and the two
conjectures of Jeff Sponaugle recorded at OEIS A011791 and A011792.
-/
import AnimalLimit
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries

/-- Extract a linear factor with constant term 2 from the difference. -/
theorem unique {d : ℕ} (odd : d%2=1) {Q : PS} (c : constantCoeff Q = 1)
    (e : Q^2 = 1+X+X*Q^(d+2)) : P d = Q := by
  let G := ∑ i ∈ range (d+2), P d ^ i * Q ^ (d+2-1-i)
  have factor : G*(P d-Q) = P d^(d+2)-Q^(d+2) := geom_sum₂_mul _ _ _
  have nonzero : P d+Q-X*G ≠ 0 := by
    intro h
    have eq := congrArg (constantCoeff (R:=ℤ)) h
    norm_num [c] at eq
  have prod : (P d+Q-X*G)*(P d-Q) = 0 := by
    rw [sub_mul,← sq_sub_sq,mul_assoc,factor,equation d odd,e]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left nonzero)

theorem unique_solution (d : ℕ) (odd : d%2=1) :
    ∃! Q : PS, constantCoeff Q = 1 ∧ Q^2 = 1+X+X*Q^(d+2) :=
  ⟨P d,⟨P_zero d,equation d odd⟩,fun _ e => (unique odd e.1 e.2).symm⟩

theorem count_as_coeff {d : ℕ} (odd : d%2=1) {Q : PS} (c : constantCoeff Q = 1)
    (e : Q^2 = 1+X+X*Q^(d+2)) (n : ℕ) : (count d n : ℤ) = coeff (n+1) Q := by
  rw [← P_coeff,unique odd c e]

/-- The shift identity A011791(n) = A259757(n+1), where Q is the
series defining A259757. -/
theorem A011791_eq_A259757 {Q : PS} (c : constantCoeff Q = 1)
    (e : Q^2 = 1+X+X*Q^5) (n : ℕ) : (count 3 n : ℤ) = coeff (n+1) Q :=
  count_as_coeff (d:=3) (by decide) c e n

/-- The shift identity A011792(n) = A295537(n+1), where Q is the
series defining A295537. -/
theorem A011792_eq_A295537 {Q : PS} (c : constantCoeff Q = 1)
    (e : Q^2 = 1+X+X*Q^7) (n : ℕ) : (count 5 n : ℤ) = coeff (n+1) Q :=
  count_as_coeff (d:=5) (by decide) c e n

theorem P_plus_one (d : ℕ) : P d + 1 ≠ 0 := by
  intro h
  have eq := congrArg (constantCoeff (R:=ℤ)) h
  norm_num at eq

theorem A011791 : gf 3 =
    1 + 2*X*gf 3 + 4*X^2*gf 3^2 + 3*X^3*gf 3^3 + X^4*gf 3^4 := by
  apply mul_left_cancel₀ (show (X : PS)*(P 3+1) ≠ 0 from mul_ne_zero X_ne_zero (P_plus_one 3))
  apply sub_eq_zero.mp
  calc
    _ = (P 3)^2-(1+X+X*(P 3)^5) := by unfold P; ring
    _ = 0 := sub_eq_zero.mpr (equation 3 (by decide))

theorem A011792 : gf 5 =
    1 + 3*X*gf 5 + 9*X^2*gf 5^2 + 13*X^3*gf 5^3 + 11*X^4*gf 5^4 +
      5*X^5*gf 5^5 + X^6*gf 5^6 := by
  apply mul_left_cancel₀ (show (X : PS)*(P 5+1) ≠ 0 from mul_ne_zero X_ne_zero (P_plus_one 5))
  apply sub_eq_zero.mp
  calc
    _ = (P 5)^2-(1+X+X*(P 5)^7) := by unfold P; ring
    _ = 0 := sub_eq_zero.mpr (equation 5 (by decide))

end HalfAnimals
