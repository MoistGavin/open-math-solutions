/-
Degree exactly four over ℚ(x). We state this with cleared denominators:
there is a nonzero quartic relation and there is no nonzero relation of
degree at most three. Both assertions are about the series of the counts.
-/
import TernaryCubic

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes.Degree
open Polynomial

def HasQuartic (G : Series) : Prop :=
  ∃ a b c d e : Poly, e ≠ 0 ∧ i a + i b*G + i c*G^2 + i d*G^3 + i e*G^4 = 0

theorem quartic_affine {u v G : Series} {l m p q : Poly}
    (hu : u^2=i delta) (hv : v^2=i epsilon) (hl : l ≠ 0)
    (eq : i l*G+i m = i p*u+i q*v) : HasQuartic G := by
  let P := p^2*delta
  let Q := q^2*epsilon
  have e : (i l*G+i m)^4-2*(i P+i Q)*(i l*G+i m)^2+(i P-i Q)^2=0 := by
    unfold P Q
    rw [eq,map_mul,map_mul,map_pow,map_pow,← hu,← hv]
    ring
  refine ⟨m^4-2*(P+Q)*m^2+(P-Q)^2,4*l*m^3-4*(P+Q)*l*m,
    6*l^2*m^2-2*(P+Q)*l^2,4*l^3*m,l^4,pow_ne_zero _ hl,?_⟩
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat]
  linear_combination e

def toRat := PowerSeries.map (Int.castRingHom ℚ)
def G := toRat gf
def u := toRat (2*PowerSeries.X*t-(1-PowerSeries.X))
def v := toRat (2*PowerSeries.X*s-1)

def slope : Poly := 2*X*(X*(1-X)^2*(1+X)*(1-2*X))
def intercept : Poly := -(1-2*X)*(1+X-5*X^2+2*X^3-2*X^4+3*X^6-2*X^7)
def wt : Poly := (1-2*X)*(1+X-3*X^2+3*X^3-X^4-2*X^5+2*X^6)
def ws : Poly := X*(1-X)^2*(1+X)*(1+X^2)

theorem toRat_X : toRat PowerSeries.X = i X :=
  (PowerSeries.map_X _).trans Polynomial.coe_X.symm

theorem u_square : u^2=i delta := by
  have h : (2*PowerSeries.X*t-(1-PowerSeries.X))^2 =
      (1-PowerSeries.X)^2 - 4*PowerSeries.X^2 := by
    linear_combination -4*PowerSeries.X*teq
  rw [u,← map_pow,h,delta]
  simp only [map_sub,map_mul,map_pow,map_ofNat,map_one,toRat_X]

theorem v_square : v^2=i epsilon := by
  have h : (2*PowerSeries.X*s-1)^2 = 1 - 4*PowerSeries.X^2 := by
    linear_combination -4*PowerSeries.X*seq
  rw [v,← map_pow,h,epsilon]
  simp only [map_sub,map_mul,map_pow,map_ofNat,map_one,toRat_X]

theorem lifted : i slope*G+i intercept = i wt*u+i ws*v := by
  have e := congrArg toRat two_roots
  unfold lead denom base shape p q at e
  unfold slope G intercept wt u ws v
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_neg,map_one,toRat_X] at e ⊢
  exact e

theorem slope_ne : slope ≠ 0 := by
  intro h
  have e := congrArg (eval (2 : ℚ)) h
  norm_num [slope] at e

theorem exact_degree_four : HasQuartic G ∧ NoCubic G := by
  have ht : wt ≠ 0 := by
    intro h
    have e := congrArg (eval (0 : ℚ)) h
    norm_num [wt] at e
  have hs : ws ≠ 0 := by
    intro h
    have e := congrArg (eval (2 : ℚ)) h
    norm_num [ws] at e
  have ne : wt^2*delta ≠ ws^2*epsilon := by
    intro h
    have e := congrArg (eval (0 : ℚ)) h
    norm_num [wt,ws,delta,epsilon] at e
  refine ⟨quartic_affine u_square v_square slope_ne lifted,?_⟩
  apply affine (m:=intercept) slope_ne
  rw [lifted]
  exact weighted u_square v_square ht hs ne

end TernaryPrefixes.Degree
