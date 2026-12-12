/-
The five coefficient polynomials in Mikhail Smirnov's conjecture for
OEIS A321839, in the order and factorization of a321839_1.txt.
-/
import TernaryRadicals

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

def middle (x : PS) :=
  1+x-14*x^2+4*x^3+47*x^4-59*x^5+56*x^6-101*x^7+66*x^8+
  36*x^9-113*x^10+137*x^11-75*x^12-34*x^13+64*x^14-24*x^15

def inner (x : PS) :=
  1-x-8*x^2+10*x^3+15*x^4-22*x^5-35*x^6+84*x^7-56*x^8-
  29*x^9+89*x^10-68*x^11-4*x^12+36*x^13-16*x^14

def last (x : PS) :=
  6-6*x-79*x^2+150*x^3+236*x^4-880*x^5+486*x^6+1229*x^7-2065*x^8-
  137*x^9+3804*x^10-4239*x^11-542*x^12+6059*x^13-6085*x^14+456*x^15+
  4755*x^16-4806*x^17+1103*x^18+1880*x^19-1953*x^20+512*x^21+
  344*x^22-288*x^23+64*x^24

def c4 (x : PS) := x^5*(1-2*x)^2*(1+x)^4*(1-x)^8

def c3 (x : PS) := -2*x^3*(1-2*x)^2*(1+x)^3*(1-x)^6*shape x

def c2 (x : PS) := x*(1-2*x)*(1+x)^2*(1-x)^4*middle x

def c1 (x : PS) := -(1+x)*(1-2*x)*(1-x)^2*shape x*inner x

def c0 (x : PS) := x^3*last x

def scale (x : PS) := 16*x^3*(1-2*x)^2

theorem expand_quartic (x A : PS) :
    quartic x A =
      (lead x)^4*A^4 + 4*(lead x)^3*base x*A^3 +
      (4*(lead x)^2*(base x)^2+2*(lead x)^2*((base x)^2-alpha x-beta x))*A^2 +
      4*lead x*base x*((base x)^2-alpha x-beta x)*A +
      (((base x)^2-alpha x-beta x)^2-4*alpha x*beta x) := by
  unfold quartic
  ring

set_option maxHeartbeats 1200000 in
theorem inner_eq (x : PS) :
    (base x)^2-alpha x-beta x = 2*x*(1-2*x)*inner x := by
  unfold base shape alpha beta p q inner
  ring

theorem middle_eq (x : PS) : (1-2*x)*(shape x)^2+x*inner x = middle x := by
  unfold shape inner middle
  ring

set_option maxHeartbeats 2500000 in
theorem last_eq (x : PS) :
    (2*x*(1-2*x)*inner x)^2-4*alpha x*beta x = scale x*c0 x := by
  unfold scale c0 last inner alpha beta p q
  ring

theorem quartic_eq (x A : PS) :
    quartic x A = scale x*(c4 x*A^4+c3 x*A^3+c2 x*A^2+c1 x*A+c0 x) := by
  rw [expand_quartic,inner_eq,last_eq]
  unfold c4 c3 c2 c1 base lead denom scale
  rw [← middle_eq]
  ring

end TernaryPrefixes
