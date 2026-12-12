import ShapeSeries

/-! From the finite placement sums to the exact A403164 identity. -/
namespace IncCycles.Series
open PowerSeries Finset

noncomputable def twoSeries : PS := X^6*c^3*g^2*seq (t+t)

private theorem inner (i j p q n : ℕ) :
    coeff n (X^(6+2*(i+j))*c*g*g*t^p*t^q) =
    ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1),
      if 6+2*(p+q+z+i+j)+h+k=n then (Corner.K p q z : ℤ) else 0 := by
  have e : X^(6+2*(i+j))*c*g*g*t^p*t^q =
      X^(6+2*(i+j)+2*(p+q))*c^(p+q+1)*g*g := by
    rw [t,mul_pow,mul_pow,pow_add X _ (2*(p+q)),pow_mul X 2 (p+q),
      pow_add (X^2),pow_succ c,pow_add c]
    ring
  rw [e,diagonals]
  refine sum_congr rfl fun h _ => sum_congr rfl fun k _ => sum_congr rfl fun z _ => ?_
  rw [show 6+2*(i+j)+2*(p+q)+h+k+2*z=6+2*(p+q+z+i+j)+h+k by omega]

private theorem middle (i j n : ℕ) :
    coeff n (X^6*c^3*g^2*t^i*t^j) =
    ∑ p ∈ range (n+1), ((j+p).choose p : ℤ) *
      ∑ q ∈ range (n+1), ((i+q).choose q : ℤ) *
        coeff n (X^(6+2*(i+j))*c*g*g*t^p*t^q) := by
  let a := X^(6+2*(i+j))*c*g*g
  have e : X^6*c^3*g^2*t^i*t^j = a * c^(i+1) * c^(j+1) := by
    unfold a t
    rw [mul_pow,mul_pow,pow_add X 6,pow_mul X 2,pow_add (X^2),
      pow_succ c i,pow_succ c j]
    ring
  rw [e,c_eq_seq,seq_power_right _ t_zero]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_right_comm _ (_^(i+1)),seq_power_right _ t_zero,← c_eq_seq]

theorem two_coeff (n : ℕ) : coeff n twoSeries = (twoCount n : ℤ) := by
  rw [twoSeries,weave _ t_zero t_zero,twoCount]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,middle,inner]

theorem one_cleared : (1-X)^2*(1-X-t)*oneSeries = X*t*(1-X+t) := by
  have minus : 1-X-t = (1-X)*(1-v) := by
    rw [v,mul_sub,mul_one,mul_left_comm _ t,g_cancel,mul_one]
  have plus : 1-X+t = (1-X)*(1+v) := by
    rw [v,mul_add,mul_one,mul_left_comm _ t,g_cancel,mul_one]
  rw [minus,plus,oneSeries]
  calc
    _ = ((1-X)*g)^2*((1-v)*seq v)*(X^3*c)*((1-X)*(1+v)) := by ring
    _ = _ := by rw [g_cancel,seq_cancel v_zero,one_pow,one_mul,one_mul,t]; ring

theorem two_cleared : (1-X)^2*D*twoSeries = t^3 := by
  have ds : D * seq (t+t) = 1 := by
    rw [D,two_mul t,seq_cancel (by simp [t_zero])]
  rw [twoSeries]
  calc
    _ = ((1-X)*g)^2*(D*seq (t+t))*(X^2*c)^3 := by ring
    _ = _ := by rw [g_cancel,ds,t,one_pow,one_mul,one_mul]

/-- The finite placement counts, with the actual avoiding involutions. -/
noncomputable def fromShapes : PS :=
  PowerSeries.mk fun n => ((classCount n 0 + oneCount n + twoCount n : ℕ) : ℤ)

theorem fromShapes_eq : fromShapes = A 0 + oneSeries + twoSeries := by
  ext n
  rw [fromShapes,coeff_mk,map_add,map_add,A_coeff,one_coeff,two_coeff,
    Nat.cast_add,Nat.cast_add]

theorem shape_formula :
    2*X*(1-X)^2*D*fromShapes =
      1+3*X-2*X^2-7*X^3-(1+X+2*X^2-3*X^3)*D := by
  have hne : 1-X-t ≠ 0 := by
    intro h
    have := congrArg constantCoeff h
    simp [t_zero] at this
  rw [fromShapes_eq]
  exact combine X t _ _ _ t_eq hne zero_cleared one_cleared two_cleared

noncomputable def solution : PS := PowerSeries.mk fun n => (total n : ℤ)

/-- The only two inputs are the finite counts of permutations from placements. -/
theorem from_placements (h₁ : ∀ n, classCount n 1 = oneCount n)
    (h₂ : ∀ n, classCount n 2 = twoCount n) :
    2*X*(1-X)^2*D*solution =
      1+3*X-2*X^2-7*X^3-(1+X+2*X^2-3*X^3)*D := by
  have h : solution = fromShapes := by
    ext n
    rw [solution,fromShapes,coeff_mk,coeff_mk,class_sum,h₁,h₂]
  rw [h,shape_formula]

end IncCycles.Series
