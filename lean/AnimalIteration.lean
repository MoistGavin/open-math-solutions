/-
A positive equation for all odd d = 2m+1, and a finite iteration computing
the nth count from m and n alone.
-/
import AnimalResults

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries

def oddPowers (m : ℕ) (Q : PS) := ∑ j ∈ range (m+1), Q^(2*j+1)

theorem telescoping (m : ℕ) (Q : PS) :
    oddPowers m Q * (Q^2-1) = Q^(2*m+1+2)-Q := by
  have h : oddPowers m Q = (∑ j ∈ range (m+1), (Q^2)^j) * Q := by
    unfold oddPowers
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    rw [pow_succ,pow_mul]
  rw [h,mul_right_comm,geom_sum_mul,← pow_mul,
    show 2*m+1+2 = 2*(m+1)+1 by omega,pow_succ]
  ring

/-- Each application fixes one further coefficient of the animal series. -/
def next (m : ℕ) (A : PS) := 1 + X*A * oddPowers m (1+X*A)

theorem positive (m : ℕ) : gf (2*m+1) = next m (gf (2*m+1)) := by
  let d := 2*m+1
  have odd : d%2=1 := by unfold d; omega
  have drop : P d - 1 = X * gf d := by simp [P]
  apply mul_left_cancel₀ (show (X : PS)*(P d+1) ≠ 0 from mul_ne_zero X_ne_zero (P_plus_one d))
  apply sub_eq_zero.mp
  change X*(P d+1)*gf d-X*(P d+1)*(1+X*gf d*oddPowers m (P d)) = 0
  calc
    _ = (P d+1)*(X*gf d-X*(1+X*gf d*oddPowers m (P d))) := by ring
    _ = (P d)^2-1-X*(1+P d+oddPowers m (P d)*((P d)^2-1)) := by rw [← drop]; ring
    _ = (P d)^2-(1+X+X*P d^(d+2)) := by rw [telescoping]; unfold d; ring
    _ = 0 := sub_eq_zero.mpr (equation d odd)

variable {n : ℕ} {a b c e : PS}

theorem EqTo.mul (u : EqTo n a b) (v : EqTo n c e) : EqTo n (a*c) (b*e) :=
  (u.mul_right c).trans (v.mul_left b)

theorem EqTo.pow (u : EqTo n a b) (k : ℕ) : EqTo n (a^k) (b^k) := by
  induction k with
  | zero => simp [EqTo]
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul u

theorem EqTo.shift (u : EqTo n a b) : EqTo (n+1) (X*a) (X*b) := by
  intro i hi
  rw [← pow_one (X : PS),coeff_X_pow_mul',coeff_X_pow_mul']
  split
  · exact u (i-1) (by omega)
  · rfl

theorem EqTo.oddPowers (u : EqTo n a b) (m : ℕ) :
    EqTo n (HalfAnimals.oddPowers m a) (HalfAnimals.oddPowers m b) := by
  intro i hi
  unfold HalfAnimals.oddPowers
  rw [map_sum,map_sum]
  exact sum_congr rfl fun j _ => u.pow (2*j+1) i hi

theorem EqTo.improve (u : EqTo n a b) (m : ℕ) : EqTo (n+1) (next m a) (next m b) :=
  (u.shift.mul ((u.shift.add_left 1).oddPowers m)).add_left 1

theorem iterate_correct (m n : ℕ) : EqTo n (gf (2*m+1)) ((next m)^[n] 1) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rw [coeff_zero_eq_constantCoeff_apply,coeff_zero_eq_constantCoeff_apply,positive m]
    simp [next]
  | succ n ih =>
    rw [Function.iterate_succ_apply',positive m]
    exact ih.improve m

/-- The nth count is a coefficient of an explicit polynomial after n iterations. -/
theorem count_iteration (m n : ℕ) :
    (count (2*m+1) n : ℤ) = coeff n ((next m)^[n] 1) := by
  rw [← iterate_correct m n n (le_refl _),gf,coeff_mk]

@[simp] theorem count_zero (m : ℕ) : count (2*m+1) 0 = 1 := by
  have h := count_iteration m 0
  simpa [coeff_one] using h

/-- The factors P contain only counts of strictly smaller animals in this sum. -/
theorem count_successor (m n : ℕ) :
    (count (2*m+1) (n+1) : ℤ) =
      ∑ ij ∈ antidiagonal n, (count (2*m+1) ij.1 : ℤ) *
        ∑ j ∈ range (m+1), coeff ij.2 ((P (2*m+1))^(2*j+1)) := by
  have h : coeff (n+1) (gf (2*m+1)) = count (2*m+1) (n+1) := by rw [gf,coeff_mk]
  rw [← h,positive m,next,map_add,coeff_one,if_neg (by omega),zero_add,mul_assoc,
    ← pow_one (X : PS),coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel,coeff_mul]
  apply sum_congr rfl
  intro ij _
  rw [oddPowers,map_sum,pow_one,gf,coeff_mk]
  rfl

end HalfAnimals
