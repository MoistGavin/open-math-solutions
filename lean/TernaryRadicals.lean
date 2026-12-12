/-
Complete two squares and eliminate their signs with a single quartic.
-/
import TernaryLinear

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

def lead (x : PS) := 2*x*denom x
def shape (x : PS) := 1+x-5*x^2+2*x^3-2*x^4+3*x^6-2*x^7
def base (x : PS) := -(1-2*x)*shape x
def alpha (x : PS) := (p x)^2*((1-x)^2-4*x^2)
def beta (x : PS) := (q x)^2*(1-4*x^2)

theorem square_t : (p X*(2*X*t-(1-X)))^2 = alpha X := by
  rw [mul_pow,alpha]
  congr 1
  linear_combination -4*X*teq

theorem square_s : (q X*(2*X*s-1))^2 = beta X := by
  rw [mul_pow,beta]
  congr 1
  linear_combination -4*X*seq

theorem two_roots :
    lead X*gf + base X = p X*(2*X*t-(1-X)) + q X*(2*X*s-1) := by
  have center : base X = -(2*X*r X+p X*(1-X)+q X) := by
    unfold base shape r p q
    ring
  rw [center,lead,mul_assoc (2*X) (denom X) gf,linear]
  ring

def quartic (x A : PS) :=
  ((lead x*A + base x)^2 - alpha x - beta x)^2 - 4*alpha x*beta x

theorem quartic_zero : quartic X gf = 0 := by
  rw [quartic,two_roots,← square_t,← square_s]
  ring

end TernaryPrefixes
