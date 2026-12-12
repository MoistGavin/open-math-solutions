import Central
import NegBinomial

/-! Finite coefficient formulas for the one- and two-triangle constructions.
All summation indices can be bounded by n for the coefficient of degree n. -/
namespace IncCycles.Series
open PowerSeries Finset

noncomputable def g : PS := seq X
noncomputable def v : PS := t*g

theorem g_cancel : (1-X)*g = 1 := seq_cancel constantCoeff_X
theorem v_zero : constantCoeff v = 0 := by rw [v,map_mul,t_zero,zero_mul]
theorem c_eq_seq : c = seq t := (seq_eq t_zero c_cancel).symm

noncomputable def oneCount (n : ℕ) : ℕ :=
  ∑ p ∈ range (n+1), ∑ q ∈ range (n+1), if p = 0 ∨ q = 0 then
    ∑ h ∈ range (n+1), (q+h).choose h *
      ∑ k ∈ range (n+1), (p+k).choose k *
        ∑ z ∈ range (n+1),
          if 3+2*(p+q+z)+h+k = n then Corner.K p q z else 0
  else 0

noncomputable def twoCount (n : ℕ) : ℕ :=
  ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), (i+j).choose i *
    ∑ p ∈ range (n+1), (j+p).choose p *
      ∑ q ∈ range (n+1), (i+q).choose q *
        ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1),
          if 6+2*(p+q+z+i+j)+h+k = n then Corner.K p q z else 0

theorem corner_terms (b p q n : ℕ) :
    coeff n (X^b * c^(p+q+1)) =
      ∑ z ∈ range (n+1), if b+2*z = n then (Corner.K p q z : ℤ) else 0 := by
  rw [c,evenSeries,← map_pow,coeff_X_pow_mul',coeff_expand]
  by_cases h : b ≤ n ∧ 2 ∣ (n-b)
  · rw [if_pos h.1,if_pos h.2,cat_coeff,
      sum_eq_single_of_mem ((n-b)/2) (mem_range.mpr (by omega)),if_pos (by omega)]
    intro j _ hj
    exact if_neg (by omega)
  · rw [sum_eq_zero (fun j _ => if_neg (by omega))]
    split_ifs <;> first | rfl | omega

/-- The two unconstrained diagonal lists. -/
theorem diagonals (b p q n : ℕ) :
    coeff n (X^b*c^(p+q+1)*g*g) =
    ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1),
      if b+h+k+2*z=n then (Corner.K p q z : ℤ) else 0 := by
  rw [g,seq_coeff _ constantCoeff_X]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_right_comm _ (seq X),seq_coeff _ constantCoeff_X]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_right_comm (X^b) _ (X^h),← pow_add,
    mul_right_comm (X^(b+h)) _ (X^k),← pow_add,corner_terms]

noncomputable def arm (p q : ℕ) : PS :=
  X^3*c*g^2*v^(p+q)

theorem arm_terms (p q n : ℕ) :
    coeff n (arm p q) =
    ∑ h ∈ range (n+1), ((q+h).choose h : ℤ) *
      ∑ k ∈ range (n+1), ((p+k).choose k : ℤ) *
        ∑ z ∈ range (n+1),
          if 3+2*(p+q+z)+h+k = n then (Corner.K p q z : ℤ) else 0 := by
  have e : arm p q = X^(3+2*(p+q))*c^(p+q+1)*g^(p+1)*g^(q+1) := by
    rw [arm,v,t,mul_pow,mul_pow,pow_add X, pow_mul X,pow_succ c,pow_succ g,
      pow_succ g,pow_add g]
    ring
  rw [e,g,seq_power_right _ constantCoeff_X]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_right_comm _ (_^(p+1)),seq_power_right _ constantCoeff_X]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun k _ => ?_
  rw [mul_right_comm _ (c^_) (X^h),← pow_add,
    mul_right_comm _ (c^_) (X^k),← pow_add,corner_terms]
  apply congrArg (_ * ·)
  refine sum_congr rfl fun z _ => ?_
  rw [show 3+2*(p+q)+h+k+2*z=3+2*(p+q+z)+h+k by omega]

/-- Two arms sharing the empty case. -/
noncomputable def oneSeries : PS := X^3*c*g^2*(1+v)*seq v

theorem one_coeff (n : ℕ) : coeff n oneSeries = (oneCount n : ℤ) := by
  let a := X^3*c*g^2
  have e : oneSeries = a*seq v + a*seq v - a := by
    calc
      _ = a*seq v + a*seq v - a*((1-v)*seq v) := by unfold oneSeries a; ring
      _ = _ := by rw [seq_cancel v_zero,mul_one]
  have eq (p q : ℕ) : coeff n (arm p q) = coeff n (a*v^(p+q)) := rfl
  have disj (p q : ℕ) :
      (if p = 0 ∨ q = 0 then coeff n (arm p q) else 0) =
       (if p=0 then coeff n (a*v^q) else 0) +
       (if q=0 then coeff n (a*v^p) else 0) -
       (if p=0 then if q=0 then coeff n a else 0 else 0) := by
    rw [eq]
    by_cases hp : p=0 <;> by_cases hq : q=0 <;> simp [hp,hq]
  rw [e,map_sub,map_add,seq_coeff _ v_zero,oneCount]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,← arm_terms,
    disj,sum_sub_distrib,sum_add_distrib]
  simp [sum_ite_irrel]

end IncCycles.Series
