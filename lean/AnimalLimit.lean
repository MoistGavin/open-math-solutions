/-
Truncated series identities suffice to eliminate the interval width.
All equalities for the final generating function hold in ℤ⟦X⟧.
-/
import AnimalStationary

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries

def EqTo (n : ℕ) (f g : PS) : Prop := ∀ i ≤ n, coeff i f = coeff i g

variable {d n N : ℕ} {f g h : PS}

theorem EqTo.symm (eq : EqTo n f g) : EqTo n g f := fun i hi => (eq i hi).symm

theorem EqTo.trans (e : EqTo n f g) (e' : EqTo n g h) : EqTo n f h :=
  fun i hi => (e i hi).trans (e' i hi)

theorem EqTo.mul_right (eq : EqTo n f g) (a : PS) : EqTo n (f*a) (g*a) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  apply sum_congr rfl
  intro ij e
  have := mem_antidiagonal.mp e
  rw [eq ij.1 (by omega)]

theorem EqTo.mul_left (eq : EqTo n f g) (a : PS) : EqTo n (a*f) (a*g) := by
  rw [mul_comm a f,mul_comm a g]
  exact eq.mul_right a

theorem EqTo.add_left (eq : EqTo n f g) (a : PS) : EqTo n (a+f) (a+g) := by
  intro i hi
  rw [map_add,map_add,eq i hi]

theorem EqTo.cancel (eq : EqTo n (h*f) (h*g)) (unit : IsUnit h) : EqTo n f g := by
  obtain ⟨a,inv⟩ := unit.exists_left_inv
  simpa only [← mul_assoc,inv,one_mul] using eq.mul_left a

theorem ratio_pow (odd : d%2=1) (wide : d*n ≤ N) (k : ℕ) :
    EqTo n (Z d (N+k) * (P d)^k) (U^k * Z d N) := by
  induction k with
  | zero => simp [EqTo]
  | succ k ih =>
    have eq : EqTo n (Z d (N+k+1)*P d) (U*Z d (N+k)) := by
      intro i hi
      exact ratio odd i (N+k) ((Nat.mul_le_mul_left _ hi).trans (by omega))
    rw [← Nat.add_assoc,pow_succ',pow_succ',← mul_assoc,mul_assoc U]
    have e := eq.mul_right (P d ^ k)
    rw [mul_assoc U] at e
    exact e.trans (ih.mul_left U)

theorem truncated_equation (odd : d%2=1) (wide : d*n ≤ N) :
    EqTo n ((P d)^2) (1+X+X*(P d)^(d+2)) := by
  have first := ratio_pow odd (N:=N+d) (n:=n) (by omega) 2
  have last := ratio_pow odd wide (d+2)
  rw [← Nat.add_assoc] at last
  apply EqTo.cancel (h:=Z d (N+d+2)) _ (unit_Z _ _)
  apply first.trans
  have recZ : U^2 * Z d (N+d) =
      Z d (N+d+2)*(1+X) + X*(U^(d+2) * Z d N) := by
    rw [Z_step _ _ odd,pow_succ U (d+1)]
    unfold U
    ring
  rw [recZ,mul_add (Z d (N+d+2)) (1+X),mul_left_comm (Z d (N+d+2)) X]
  exact (last.symm.mul_left X).add_left _

/-- The algebraic equation for half-plane directed animals on every L_(d+1)
with d odd. P includes the empty animal and counts by total number of sites. -/
theorem equation (d : ℕ) (odd : d%2=1) : (P d)^2 = 1+X+X*(P d)^(d+2) := by
  ext n
  exact truncated_equation odd (N:=d*n) (le_refl _) n (le_refl _)

end HalfAnimals
