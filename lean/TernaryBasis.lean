/-
An elementary proof of the linear independence of 1, u, v and u*v over
ℚ(x) after clearing denominators, for square roots of delta and epsilon.
-/
import TernarySquares

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes.Degree
open Polynomial

def i : Poly →+* Series := Polynomial.coeToPowerSeries.ringHom

theorem reflect {a b : Poly} (e : i a = i b) : a=b := Polynomial.coe_injective ℚ e

variable {a b c d P : Poly} {u v : Series}

theorem independent_two (ns : NonSquare P) (hu : u^2=i P) (h : i a + i b * u=0) :
    a=0 ∧ b=0 := by
  apply ns
  apply reflect
  rw [map_mul,map_pow,map_pow,← hu]
  linear_combination (i a-i b*u)*h

theorem independent_three (hu : u^2=i delta) (hv : v^2=i epsilon)
    (h : i a + i b * u + i c * v=0) : a=0 ∧ b=0 ∧ c=0 := by
  have e : i (a^2+b^2*delta-c^2*epsilon)+i (2*a*b)*u=0 := by
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,← hu,← hv]
    linear_combination (i a+i b*u-i c*v)*h
  obtain ⟨diff,prod⟩ := independent_two delta_ns hu e
  have bz : b=0 := by
    by_cases az : a=0
    · have rel : b^2*delta=c^2*epsilon := by simpa [az,sub_eq_zero] using diff
      have prod' : (c*epsilon)^2=b^2*(delta*epsilon) := by
        rw [← mul_assoc,rel]
        ring
      exact (both_ns _ _ prod').2
    · exact eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero az) prod
  rw [bz,map_zero,zero_mul,add_zero] at h
  obtain ⟨az,cz⟩ := independent_two epsilon_ns hv h
  exact ⟨az,bz,cz⟩

theorem independent_four (hu : u^2=i delta) (hv : v^2=i epsilon)
    (h : i a + i b * u + i c * v + i d * (u*v)=0) : a=0 ∧ b=0 ∧ c=0 ∧ d=0 := by
  have e : i (a*c-b*d*delta)+i (b*c-a*d)*u+i (c^2-d^2*delta)*v=0 := by
    simp only [map_sub,map_mul,map_pow,← hu]
    linear_combination (i c-i d*u)*h
  have diff := (independent_three hu hv e).2.2
  obtain ⟨cz,dz⟩ := delta_ns c d (sub_eq_zero.mp diff)
  rw [cz,dz,map_zero,zero_mul,zero_mul,add_zero,add_zero] at h
  obtain ⟨az,bz⟩ := independent_two delta_ns hu h
  exact ⟨az,bz,cz,dz⟩

end TernaryPrefixes.Degree
