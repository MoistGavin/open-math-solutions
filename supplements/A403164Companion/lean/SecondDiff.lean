import OEIS403164
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Second differences of the A403164 counts. Index n in diff is
the first of the three indices. All formulas are exact integer identities. -/
namespace IncCycles.Rates
open PowerSeries Series

def diff (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  (f (n+2) : ℤ) - 2 * f (n+1) + f n

noncomputable def bin (n : ℕ) := (Nat.centralBinom n : ℤ)
noncomputable def f₀ (n : ℕ) := classCount n 0
noncomputable def f₁ (n : ℕ) := classCount n 1
noncomputable def f₂ (n : ℕ) := classCount n 2

private noncomputable def quad (u v w : ℤ) (s : PS) :=
  C u*s + C v*(X*s) + C w*(X*(X*s))

private theorem quad_coeff (u v w : ℤ) (s : PS) (n : ℕ) :
    coeff (n+2) (quad u v w s) =
      u*coeff (n+2) s + v*coeff (n+1) s + w*coeff n s := by
  simp only [quad,map_add,coeff_C_mul,coeff_succ_X_mul]

private theorem quad_zero (u v w : ℤ) (n : ℕ) (hn : 0 < n) :
    coeff (n+2) (quad u v w 1) = 0 := by
  simp [quad_coeff,coeff_one,hn.ne']

private theorem diff_coeff (s : PS) (f : ℕ → ℕ) (h : ∀ n, coeff n s = (f n : ℤ)) (n : ℕ) :
    coeff (n+2) (2*(1-X)^2*s) = 2*diff f n := by
  have e : (2*(1-X)^2*s) = quad 2 (-4) 2 s := by
    simp only [quad,map_neg,map_ofNat]
    ring
  rw [e,quad_coeff,h,h,h,diff]
  ring

private theorem D_ne : D ≠ 0 := by
  intro h
  have he := D_zero
  rw [h,map_zero] at he
  contradiction

private theorem one_eq :
    2*(1-X)^2*A 1 = quad 2 1 (-6) B - quad 2 1 (-2) 1 := by
  have hs : 1-X-t ≠ 0 := by
    intro h
    have q := congrArg constantCoeff h
    simp [t_zero] at q
  rw [class_one_series]
  apply mul_left_cancel₀ (mul_ne_zero hs D_ne)
  simp only [quad,map_ofNat,map_one,map_neg]
  calc
    _ = 2 * ((1-X)^2*(1-X-t)*oneSeries) * D := by ring
    _ = (1-X-t)*((2+X-6*X^2)-(2+X-2*X^2)*D) := by
      rw [one_cleared,D,show 2 * (X*t*(1-X+t)) = 2*X*t*(1+t)-2*X^2*t by ring,← t_eq]
      linear_combination -2 * t * t_eq
    _ = _ := by
      conv_lhs => arg 2; lhs; rw [← mul_one (2+X-6*X^2),← B_cancel]
      ring

private theorem two_eq :
    2*(1-X)^2*A 2 = quad 1 0 (-3) B - quad 1 0 (-1) 1 := by
  rw [class_two_series]
  apply mul_left_cancel₀ D_ne
  simp only [quad,map_neg,map_one,map_zero,map_ofNat]
  calc
    _ = 2*((1-X)^2*D*twoSeries) := by ring
    _ = 1-3*X^2-(1-X^2)*D := by rw [two_cleared,D,← t_eq]; ring
    _ = _ := by
      conv_lhs => lhs; rw [← mul_one (1-3*X^2)]; rhs; rw [← B_cancel]
      ring

private theorem all_eq :
    X*(2*(1-X)^2*oeisSeries) =
      B+X*quad 3 (-2) (-7) B - (1+X*quad 1 2 (-3) 1) := by
  simp only [quad,map_neg,map_one,map_ofNat]
  calc
    _ = (2*X*(1-X)^2*D*oeisSeries)*B := by
      calc
        _ = X*(2*(1-X)^2*oeisSeries)*(D*B) := by rw [B_cancel,mul_one]
        _ = _ := by ring
    _ = _ := by
      rw [cleared,sub_mul,mul_assoc _ D B,B_cancel]
      ring

theorem one_diff (n : ℕ) (hn : 0 < n) : 2*diff f₁ n =
    2*coeff (n+2) B + coeff (n+1) B - 6*coeff n B := by
  rw [← diff_coeff (A 1) f₁ (A_coeff 1),one_eq,map_sub,quad_coeff,quad_zero _ _ _ _ hn]
  ring

theorem two_diff (n : ℕ) (hn : 0 < n) : 2*diff f₂ n =
    coeff (n+2) B - 3*coeff n B := by
  rw [← diff_coeff (A 2) f₂ (A_coeff 2),two_eq,map_sub,quad_coeff,quad_zero _ _ _ _ hn]
  ring

theorem all_diff (n : ℕ) (hn : 0 < n) : 2*diff oeisCount n =
    coeff (n+3) B + 3*coeff (n+2) B - 2*coeff (n+1) B - 7*coeff n B := by
  rw [← diff_coeff oeisSeries oeisCount oeis_coeff,← coeff_succ_X_mul,all_eq,
    map_sub,map_add,map_add,coeff_succ_X_mul,coeff_succ_X_mul,
    quad_coeff,quad_zero _ _ _ _ hn,coeff_one,if_neg (by omega)]
  ring

theorem evenB (m : ℕ) : coeff (2*m) B = bin m := by
  rw [B,evenSeries,coeff_expand_mul,mid_coeff]
  rfl

theorem oddB (m : ℕ) : coeff (2*m+1) B = 0 :=
  coeff_expand_of_not_dvd 2 (by decide) _ (by omega)

theorem bin_rec (m : ℕ) : ((m:ℤ)+1) * bin (m+1) = 2*(2*m+1)*bin m := by
  unfold bin
  exact_mod_cast Nat.succ_mul_centralBinom_succ m

theorem bin_cat (m : ℕ) : bin m = ((m:ℤ)+1) * catalan m := by
  unfold bin
  exact_mod_cast (succ_mul_catalan_eq_centralBinom m).symm

theorem next_bin (m : ℕ) : bin (m+1) = 2*(2*(m:ℤ)+1)*catalan m := by
  have h := bin_rec m
  rw [bin_cat m] at h
  apply mul_left_cancel₀ (show (m:ℤ)+1 ≠ 0 by omega)
  rw [h]
  ring

end IncCycles.Rates
