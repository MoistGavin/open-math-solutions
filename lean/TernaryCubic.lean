/-
A weighted sum of the two roots has degree four. The property that there
is no relation through degree three is invariant under affine changes with
a nonzero polynomial leading coefficient.
-/
import TernaryBasis

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes.Degree

def NoCubic (W : Series) : Prop :=
  ∀ a b c d : Poly, i a + i b*W + i c*W^2 + i d*W^3 = 0 →
    a=0 ∧ b=0 ∧ c=0 ∧ d=0

variable {p q l m : Poly} {u v G : Series}

theorem weighted (hu : u^2=i delta) (hv : v^2=i epsilon)
    (hp : p≠0) (hq : q≠0) (ne : p^2*delta ≠ q^2*epsilon) :
    NoCubic (i p*u+i q*v) := by
  intro a b c d h
  let P := p^2*delta
  let Q := q^2*epsilon
  have eq :
      i (a+c*(P+Q)) + i (p*(b+d*(P+3*Q)))*u + i (q*(b+d*(3*P+Q)))*v +
        i (2*p*q*c)*(u*v)=0 := by
    unfold P Q
    simp only [map_add,map_mul,map_pow,map_ofNat,← hu,← hv]
    linear_combination h
  obtain ⟨first,left,right,last⟩ := independent_four hu hv eq
  have cz := eq_zero_of_ne_zero_of_mul_left_eq_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero hp) hq) last
  have e1 := eq_zero_of_ne_zero_of_mul_left_eq_zero hp left
  have e2 := eq_zero_of_ne_zero_of_mul_left_eq_zero hq right
  have dz : d=0 := by
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ne))
    change 2*(P-Q)*d = 0
    linear_combination e2-e1
  have az : a=0 := by simpa [cz] using first
  have bz : b=0 := by simpa [dz] using e1
  exact ⟨az,bz,cz,dz⟩

theorem affine (hl : l ≠ 0) (W : NoCubic (i l*G+i m)) : NoCubic G := by
  intro a b c d h
  have e : i (l^3*a-m*l^2*b+m^2*l*c-m^3*d) +
      i (l^2*b-2*m*l*c+3*m^2*d)*(i l*G+i m) +
      i (l*c-3*m*d)*(i l*G+i m)^2 + i d*(i l*G+i m)^3=0 := by
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
    linear_combination (i l)^3*h
  obtain ⟨first,second,third,dz⟩ := W _ _ _ _ e
  have cz : c=0 := by
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero hl
    simpa [dz] using third
  have bz : b=0 := by
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero 2 hl)
    simpa [dz,cz] using second
  have az : a=0 := by
    apply eq_zero_of_ne_zero_of_mul_left_eq_zero (pow_ne_zero 3 hl)
    simpa [dz,cz,bz] using first
  exact ⟨az,bz,cz,dz⟩

end TernaryPrefixes.Degree
