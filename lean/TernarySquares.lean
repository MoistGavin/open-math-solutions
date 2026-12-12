/-
None of the two radicands or their product is a rational square.
The proof counts multiplicities at two rational points.
-/
import TernaryResult
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Rat.Cast.Defs

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes.Degree
open Polynomial

abbrev Poly := Polynomial ℚ
abbrev Series := PowerSeries ℚ

def delta := (1-(X : Poly))^2-4*X^2
def epsilon := 1-4*(X : Poly)^2

/-- A square in ℚ(x) would give a nontrivial relation after clearing denominators. -/
def NonSquare (P : Poly) : Prop :=
  ∀ a b : Poly, a^2=b^2*P → a=0 ∧ b=0

theorem simple_root {P : Poly} (r : ℚ) (H : Poly) (e : P=(X-C r)*H) (hr : H.eval r ≠ 0) :
    NonSquare P := by
  have hn : ¬H.IsRoot r := mt IsRoot.def.mp hr
  have ne : H ≠ 0 := by intro z; apply hr; rw [z,eval_zero]
  have pn : P ≠ 0 := by rw [e]; exact mul_ne_zero (X_sub_C_ne_zero _) ne
  have one : rootMultiplicity r P=1 := by
    rw [e,rootMultiplicity_mul (mul_ne_zero (X_sub_C_ne_zero _) ne),
      rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero hn,add_zero]
  intro a b h
  by_cases hb : b=0
  · rw [hb,zero_pow (by decide : 2 ≠ 0),zero_mul] at h
    exact ⟨eq_zero_of_pow_eq_zero h,hb⟩
  have nn := mul_ne_zero (pow_ne_zero 2 hb) pn
  have an : a^2 ≠ 0 := by rw [h]; exact nn
  have eq := congrArg (rootMultiplicity r) h
  rw [rootMultiplicity_mul nn,one] at eq
  rw [sq] at an
  rw [sq,sq,rootMultiplicity_mul an,rootMultiplicity_mul (mul_ne_zero hb hb)] at eq
  omega

theorem delta_ns : NonSquare delta := by
  apply simple_root (-1) (1-3*X)
  · unfold delta
    rw [map_neg,map_one]
    ring
  · norm_num

theorem epsilon_ns : NonSquare epsilon := by
  apply simple_root (1/2) (-2*(1+2*X))
  · unfold epsilon
    have twice : 2 * (C (1/2 : ℚ) : Poly) = 1 := by
      rw [← map_ofNat C 2,← map_mul]
      norm_num
    linear_combination -(1+2*X)*twice
  · norm_num

theorem both_ns : NonSquare (delta*epsilon) := by
  apply simple_root (-1) ((1-3*X)*epsilon)
  · unfold delta
    rw [map_neg,map_one]
    ring
  · norm_num [epsilon]

end TernaryPrefixes.Degree
