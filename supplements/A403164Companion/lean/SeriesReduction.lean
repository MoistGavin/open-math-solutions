import Mathlib.Tactic.Ring

/-!
Algebraic last step of A403164, valid in particular for formal series over
the rationals. Here t = x² C(x²), so t*(1-t) = x² and D = 1-2*t is the
square root with constant coefficient 1. The three input identities have
their denominators cleared. No division by x is needed.
-/

namespace IncCycles
variable {R : Type*} [CommRing R]

theorem root_square (x t : R) (h : t*(1-t) = x^2) : (1-2*t)^2 = 1-4*x^2 := by
  rw [← h]
  ring

theorem combine [NoZeroDivisors R] (x t A₀ A₁ A₂ : R)
    (h : t*(1-t) = x^2) (hs : 1-x-t ≠ 0)
    (h₀ : x*(1-2*t)*A₀ = x*(1+2*x)-(1-2*t)*t)
    (h₁ : (1-x)^2*(1-x-t)*A₁ = x*t*(1-x+t))
    (h₂ : (1-x)^2*(1-2*t)*A₂ = t^3) :
    2*x*(1-x)^2*(1-2*t)*(A₀+A₁+A₂) =
      1+3*x-2*x^2-7*x^3-(1+x+2*x^2-3*x^3)*(1-2*t) := by
  apply sub_eq_zero.mp
  refine Or.resolve_left (mul_eq_zero.mp ?_) hs
  calc
    _ = 2*(1-x)^2*(1-x-t)*(x*(1-2*t)*A₀ - (x*(1+2*x)-(1-2*t)*t)) +
        2*x*(1-2*t)*((1-x)^2*(1-x-t)*A₁ - x*t*(1-x+t)) +
        2*x*(1-x-t)*((1-x)^2*(1-2*t)*A₂ - t^3) +
        2*(t*(1-t)-x^2)*(t^2*x+5*t*x^2-4*t*x+2*t+2*x^3-3*x^2+3*x-2) := by ring
    _ = 0 := by rw [h₀, h₁, h₂, h]; simp

end IncCycles
