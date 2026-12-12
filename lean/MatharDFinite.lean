/-
Explicit homogeneous linear differential equations with polynomial
coefficients for the two ordinary generating functions. The second
equation uses (1+X)d/dX − 1 to remove the initial linear term.
-/
import MatharDifferential

set_option autoImplicit false
noncomputable section
namespace Mathar
open PowerSeries

local notation "D" => derivative ℤ
local notation "P" => Polynomial ℤ
local notation "x" => (Polynomial.X : P)

def poly : List ℤ → P
  | [] => 0
  | a :: as => Polynomial.C a + poly as * x

private theorem poly_ne (a : ℤ) (l : List ℤ) (ha : a ≠ 0) : poly (a :: l) ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval (0:ℤ)) h
  simp [poly,ha] at he

def A137644.p := poly [45,-314,-36,-28,-8] * x^2
def A137644.q := poly [0,-496,72,-146,-28] * x
def A137644.r := poly [0,0,48,-90,-12]

def A137637.p := poly [-73,140,1113,1824,1240,316] * x^2
def A137637.q := poly [-195,788,5691,10668,8376,2434] * x
def A137637.r := poly [48,930,5308,10604,9868,3320]

def ode2 (a b c : P) (F : ℤ⟦X⟧) :=
  (a:ℤ⟦X⟧) * D (D F) + (b:ℤ⟦X⟧) * D F + (c:ℤ⟦X⟧) * F

def ode3 (a b c d : P) (F : ℤ⟦X⟧) :=
  (a:ℤ⟦X⟧) * D (D (D F)) + (b:ℤ⟦X⟧) * D (D F) +
  (c:ℤ⟦X⟧) * D F + (d:ℤ⟦X⟧) * F

theorem A137644.ode : p ≠ 0 ∧ ode2 p q r (generating a) = 0 := by
  refine ⟨mul_ne_zero (poly_ne _ _ (by decide)) (pow_ne_zero _ Polynomial.X_ne_zero),?_⟩
  refine Eq.trans ?_ homogeneous
  simp only [ode2,p,q,r,equation,block,poly,Polynomial.coe_mul,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_zero,Polynomial.coe_X,Polynomial.coe_C]
  ring

theorem A137637.ode : p ≠ 0 ∧ ode2 p q r (generating a) = C 48 * (1 + X) := by
  refine ⟨mul_ne_zero (poly_ne _ _ (by decide)) (pow_ne_zero _ Polynomial.X_ne_zero),?_⟩
  refine Eq.trans ?_ inhomogeneous
  simp only [ode2,p,q,r,equation,block,poly,Polynomial.coe_mul,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_zero,Polynomial.coe_X,Polynomial.coe_C]
  ring

/-- Nontrivial order-two homogeneous equation for the generating function. -/
theorem A137644.d_finite :
    ∃ u v w : P, u ≠ 0 ∧ (u:ℤ⟦X⟧) * D (D (generating a)) +
      (v:ℤ⟦X⟧) * D (generating a) + (w:ℤ⟦X⟧) * generating a = 0 :=
  ⟨p,q,r,ode⟩

/-- A linear residual k(1+X) is killed by applying (1+X)d/dX − 1. -/
theorem remove_defect {u v w : P} {F : ℤ⟦X⟧} {k : ℤ} (hu : u ≠ 0)
    (h : ode2 u v w F = C k * (1 + X)) :
    ∃ a b c d : P, a ≠ 0 ∧ ode3 a b c d F = 0 := by
  have hn : (1+x) ≠ 0 := by
    intro e
    have he := congrArg (Polynomial.eval (0:ℤ)) e
    simp at he
  refine ⟨(1+x)*u,(1+x)*(Polynomial.derivative u + v)-u,
    (1+x)*(Polynomial.derivative v+w)-v,(1+x)*Polynomial.derivative w-w,
    mul_ne_zero hn hu,?_⟩
  calc
    _ = (1+X) * D (ode2 u v w F) - ode2 u v w F := by
      simp only [ode3,ode2,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_add,
        Polynomial.coe_one,Polynomial.coe_X,map_add,Derivation.leibniz,smul_eq_mul,
        derivative_coe]
      ring
    _ = 0 := by
      rw [h]
      simp only [Derivation.leibniz,derivative_C,map_add,derivative_one,derivative_X,
        smul_eq_mul]
      ring

/-- A homogeneous polynomial differential equation of order three. -/
theorem A137637.d_finite :
    ∃ u v w z : P, u ≠ 0 ∧ (u:ℤ⟦X⟧) * D (D (D (generating a))) +
      (v:ℤ⟦X⟧) * D (D (generating a)) + (w:ℤ⟦X⟧) * D (generating a) +
      (z:ℤ⟦X⟧) * generating a = 0 :=
  remove_defect ode.1 ode.2

end Mathar
