import SeriesTools
import CornerSeries
import InvolutionCount
import SeriesReduction
import Mathlib.RingTheory.PowerSeries.Expand

/-! The central binomial series and the zero-3-cycle series.
All coefficients and identities are over the integers. -/
namespace IncCycles.Series
open PowerSeries Finset

noncomputable def cat : PS := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries

theorem cat_equation : cat ^ 2 * X + 1 = cat := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
  simpa only [cat,map_add,map_mul,map_pow,map_one,PowerSeries.map_X] using h

theorem cat_coeff (p q z : ℕ) :
    coeff z (cat ^ (p+q+1)) = (Corner.K p q z : ℤ) := by
  rw [cat,← map_pow,coeff_map,← Corner.corner_coeff]
  rfl

theorem cat_ballot (s z : ℕ) :
    coeff z (cat ^ (s+1)) =
      ((2*z+s).choose z : ℤ) - ((2*z+s).choose (z+s+1) : ℤ) := by
  rw [cat_coeff s 0 z,eq_sub_iff_add_eq]
  exact_mod_cast Corner.ballot_add s 0 z

noncomputable def mid : PS := cat * seq (X * cat^2)

private theorem summand (n i : ℕ) (hi : i ≤ n) :
    coeff n (cat * (X * cat^2)^i) =
      ((2*n).choose (n+i) : ℤ) - ((2*n).choose (n+(i+1)) : ℤ) := by
  rw [mul_pow,← pow_mul,mul_left_comm,← pow_succ',coeff_X_pow_mul',if_pos hi,
    cat_ballot,show 2*(n-i)+2*i=2*n by omega, show n-i+2*i+1=n+(i+1) by omega,
    Nat.choose_symm_of_eq_add (show 2*n=n-i+(n+i) by omega)]

theorem mid_coeff (n : ℕ) : coeff n mid = ((2*n).choose n : ℤ) := by
  rw [mid,seq_coeff cat (by simp)]
  calc
    _ = ∑ i ∈ range (n+1),
        (((2*n).choose (n+i) : ℤ) - ((2*n).choose (n+(i+1)) : ℤ)) := by
      exact sum_congr rfl fun i hi => summand n i (Nat.le_of_lt_succ (mem_range.mp hi))
    _ = _ := by
      rw [sum_range_sub' (fun i => ((2*n).choose (n+i) : ℤ)),
        Nat.choose_eq_zero_of_lt (show 2*n < n+(n+1) by omega)]
      simp

theorem mid_cancel : (1-2*X*cat)*mid = 1 := by
  rw [mid,← mul_assoc]
  have h : (1 - 2 * X * cat) * cat = 1 - X * cat^2 := by
    calc
      _ = cat - 2 * (cat ^ 2 * X) := by ring
      _ = _ := by rw [mul_comm X (cat^2),show cat^2*X=cat-1 from eq_sub_of_add_eq cat_equation]; ring
  rw [h,seq_cancel (by simp)]

noncomputable def evenSeries := expand (R := ℤ) 2 (by decide)
noncomputable def c : PS := evenSeries cat
noncomputable def t : PS := X^2 * c
noncomputable def B : PS := evenSeries mid
noncomputable def D : PS := 1 - 2*t

theorem t_zero : constantCoeff t = 0 := by simp [t]
theorem D_zero : constantCoeff D = 1 := by simp [D,t_zero]

theorem c_cancel : (1-t)*c = 1 := by
  have e := congrArg evenSeries cat_equation
  rw [map_add,map_mul,map_pow,map_one,evenSeries,expand_X] at e
  change c ^ 2 * X ^ 2 + 1 = c at e
  rw [t,sub_mul,one_mul,sub_eq_iff_eq_add]
  exact e.symm.trans (by ring)

theorem t_eq : t*(1-t) = X^2 := by
  calc
    _ = X^2*((1-t)*c) := by unfold t; ring
    _ = X^2 := by rw [c_cancel,mul_one]

theorem D_square : D^2 = 1 - 4*X^2 := root_square _ _ t_eq

theorem B_cancel : D*B = 1 := by
  have e := congrArg evenSeries mid_cancel
  rw [map_mul,map_sub,map_one,map_mul,map_mul,map_ofNat,evenSeries,expand_X] at e
  change (1-2*X^2*c)*B = 1 at e
  rw [D,t,← mul_assoc 2]
  exact e

/-- Actual permutations counted by size, filtered by the number of 3-cycles. -/
noncomputable def A (j : ℕ) : PS := PowerSeries.mk fun n => (classCount n j : ℤ)

theorem A_coeff (j n : ℕ) : coeff n (A j) = (classCount n j : ℤ) := coeff_mk _ _

theorem zero_series : A 0 = B + X*(2*B-c) := by
  have even (k : ℕ) : coeff (2*k) B = ((2*k).choose k : ℤ) := by
    rw [B,evenSeries,coeff_expand_mul,mid_coeff]
  have odd (f : PS) (k : ℕ) : coeff (2*k+1) (evenSeries f) = 0 :=
    coeff_expand_of_not_dvd _ _ _ (by omega)
  ext n
  rw [A_coeff,class_zero,map_add]
  rcases Nat.mod_two_eq_zero_or_one n with hn|hn
  · obtain ⟨k,rfl⟩ : ∃ k, n = 2*k := ⟨n/2,by omega⟩
    rw [even,show 2*k/2=k by omega]
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ k =>
      rw [show 2*(k+1)=2*k+1+1 by omega,coeff_succ_X_mul,map_sub,two_mul B,
        map_add,B,c,odd,odd]
      simp
  · obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+1 := ⟨n/2,by omega⟩
    rw [show (2*k+1)/2=k by omega,coeff_succ_X_mul,map_sub,two_mul B,map_add,even,
      B,c,odd,evenSeries,coeff_expand_mul,← pow_one cat,cat_ballot 0 k,
      Nat.choose_symm_of_eq_add (show 2*k+1=k+(k+1) by omega),
      Nat.choose_succ_succ',Nat.cast_add]
    simp only [Nat.add_zero]
    ring

theorem zero_cleared : X*D*A 0 = X*(1+2*X)-D*t := by
  rw [zero_series]
  calc
    _ = X*(1+2*X)*(D*B) - D*(X^2*c) := by ring
    _ = _ := by rw [B_cancel,mul_one,t]

end IncCycles.Series
