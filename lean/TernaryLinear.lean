/-
Eliminate the four auxiliary inverses. The word series is a rational
linear combination of 1 and two quadratic functions.
-/
import TernaryFormula

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

theorem xF : X*F 0 0 0 = t := by
  change X*(J*(1-t^1)*(1-t^1))=t
  rw [pow_one]
  linear_combination -J*teq + t*jeq

theorem F_part :
    X*(F 0 0 0*(1+X^2*(1+t)+2*X^3)) = t*(1+X+2*X^3)-X^2 := by
  rw [← mul_assoc,xF]
  linear_combination -X*teq

theorem B_part : (1-2*X)*B 0 0 = 1-s := by
  change (1-2*X)*(K*(1-s^1)) = 1-s
  rw [pow_one,← mul_assoc,keq,one_mul]

theorem correction :
    (1-X)^2*(1-X*t)^2*(X*early 0+X^2*waiting 0) = X^2*t*(2-X-X*t) := by
  have h : (1-X)^2*(1-X*t)^2*(R^2+R-t*L^2-t*L) = (1-t)*(2-X-X*t) := by
    calc
      _ = (1-X*t)^2*(((1-X)*R)^2+(1-X)*((1-X)*R)) -
          t*(1-X)^2*(((1-X*t)*L)^2+(1-X*t)*((1-X*t)*L)) := by ring
      _ = _ := by rw [req,leq]; ring
  change (1-X)^2*(1-X*t)^2*
    (X*(X^2*J*(1-t)*(R^2-t^1*L^2))+X^2*(X*J*(1-t)*(R-t^1*L))) = _
  rw [pow_one]
  calc
    _ = X^3*J*(1-t)*((1-X)^2*(1-X*t)^2*(R^2+R-t*L^2-t*L)) := by ring
    _ = X^2*(X*F 0 0 0)*(2-X-X*t) := by
      rw [h]
      change _ = X^2*(X*(J*(1-t^1)*(1-t^1)))*(2-X-X*t)
      rw [pow_one]
      ring
    _ = _ := by rw [xF]

theorem extra_part :
    (1-X)^2*(1+X)*(X*early 0+X^2*waiting 0) = t*(1-X+X^2)-X := by
  have ne : (1-X*t) ≠ 0 := by
    intro e
    have h := leq
    rw [e,zero_mul] at h
    exact zero_ne_one h
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  calc
    _ = (1+X)*((1-X)^2*(1-X*t)^2*(X*early 0+X^2*waiting 0)) := by ring
    _ = _ := by
      rw [correction]
      linear_combination (t*X^3-t*X^2+t*X-1)*teq

def denom (x : PS) := x*(1-x)^2*(1+x)*(1-2*x)
def p (x : PS) := (1-2*x)*(1+x-3*x^2+3*x^3-x^4-2*x^5+2*x^6)
def q (x : PS) := x*(1-x)^2*(1+x)*(1+x^2)
def r (x : PS) := x*(-1-x+5*x^2-x^3-2*x^4+x^5)

/-- A compact formula in the two quadratic series t and s. -/
theorem linear : denom X * gf = p X*t + q X*s + r X := by
  rw [regroup]
  unfold denom p q r
  linear_combination
    (1-X)^2*(1+X)*(1-2*X)*F_part -
    X*(1-X)^2*(1+X)*(1+X^2)*B_part + X*(1-2*X)*extra_part

end TernaryPrefixes
