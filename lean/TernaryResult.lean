/-
The quartic is satisfied by the ordinary generating function of the
literal words and determines every coefficient uniquely.
-/
import TernaryPolynomial
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

theorem scale_ne_zero : scale X ≠ 0 := by
  have h : (1-2*(X : PS)) ≠ 0 := by
    intro bad
    have eq := congrArg (constantCoeff (R:=ℤ)) bad
    norm_num at eq
  have nz : (16 : PS) ≠ 0 := by
    intro bad
    have eq := congrArg (constantCoeff (R:=ℤ)) bad
    rw [map_ofNat,map_zero] at eq
    norm_num at eq
  exact mul_ne_zero (mul_ne_zero nz (pow_ne_zero _ X_ne_zero)) (pow_ne_zero _ h)

/-- The algebraic equation proposed by Mikhail Smirnov on 23 November 2026. -/
theorem A321839 :
    c4 X*gf^4+c3 X*gf^3+c2 X*gf^2+c1 X*gf+c0 X = 0 := by
  have h := quartic_zero
  rw [quartic_eq] at h
  exact (mul_eq_zero.mp h).resolve_left scale_ne_zero

def polynomial (A : PS) := c4 X*A^4+c3 X*A^3+c2 X*A^2+c1 X*A+c0 X

theorem unique {A : PS} (h : polynomial A=0) : gf = A := by
  let W := c4 X*(gf^3+gf^2*A+gf*A^2+A^3) +
    c3 X*(gf^2+gf*A+A^2)+c2 X*(gf+A)+c1 X
  have ne : W ≠ 0 := by
    intro bad
    have eq := congrArg (constantCoeff (R:=ℤ)) bad
    norm_num [W,c4,c3,c2,c1,shape,inner] at eq
  have prod : (gf-A)*W = 0 := by
    calc
      _ = polynomial gf - polynomial A := by unfold W polynomial; ring
      _ = 0 := by rw [h,sub_zero]; exact A321839
  exact sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right ne)

theorem unique_solution : ∃! A : PS, polynomial A=0 :=
  ⟨gf,A321839,fun _ h => (unique h).symm⟩

theorem coefficient {A : PS} (h : polynomial A=0) (n : ℕ) :
    (count n : ℤ) = coeff n A := by rw [← unique h,gf_coeff]

end TernaryPrefixes
