import CornerCount
import Mathlib.RingTheory.PowerSeries.Catalan

/-! The generating function of the actual finite corner diagrams. -/
namespace IncCycles.Corner
open PowerSeries

private theorem catalan_step (m z : ℕ) :
    coeff (z+1) (catalanSeries ^ (m+1)) =
    coeff (z+1) (catalanSeries ^ m) + coeff z (catalanSeries ^ (m+2)) := by
  have h : catalanSeries^(m+1) = catalanSeries^m + catalanSeries^(m+2) * X := by
    calc
      _ = catalanSeries^m * catalanSeries := pow_succ _ _
      _ = catalanSeries^m * (catalanSeries^2 * X + 1) := by
        rw [catalanSeries_sq_mul_X_add_one]
      _ = _ := by rw [mul_add, mul_one, ← mul_assoc, ← pow_add, add_comm]
  rw [h, map_add, coeff_succ_mul_X]

theorem corner_coeff (p q z : ℕ) :
    K p q z = coeff z (catalanSeries ^ (p+q+1)) := by
  induction z generalizing p q with
  | zero => simp [base,coeff_zero_eq_constantCoeff_apply]
  | succ z ih =>
    have h₀ : K 0 0 (z+1) = coeff (z+1) (catalanSeries ^ 1) := by
      rw [show K 0 0 (z+1) = K 1 0 z from Fintype.card_congr (markMin z), ih,
        show 1+0+1=2 by decide, catalan_step 0 z]
      simp
    have advance (a b : ℕ)
        (ha : K a b (z+1) = coeff (z+1) (catalanSeries^(a+b+1))) :
        K (a+1) b (z+1) = coeff (z+1) (catalanSeries^(a+1+b+1)) := by
      rw [step, ha, ih, show a+1+b+1=a+b+1+1 by omega,
        show a+1+(b+1)+1=a+b+1+2 by omega, catalan_step (a+b+1) z]
    induction p with
    | zero =>
      rw [symmetric 0 q, Nat.zero_add]
      induction q with
      | zero => exact h₀
      | succ q hq => exact advance q 0 hq
    | succ p hp => exact advance p q hp

theorem corner_series (p q : ℕ) :
    PowerSeries.mk (fun z => Fintype.card (Corner p q z)) =
      catalanSeries ^ (p+q+1) := by
  ext n
  rw [coeff_mk]
  exact corner_coeff p q n

end IncCycles.Corner
