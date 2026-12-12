/-
Two gaps suffice in the ordered region. A product of two simple factors
solves its three-way recurrence, including both walls where a step is
forbidden. A one-gap formula subtracts the continuations with no c.
-/
import TernaryRoots

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

def F (a b c : ℕ) := J*(1-t^(a+1-b))*(1-t^(b+1-c))
def B (a b : ℕ) := K*(1-s^(a+1-b))
def E (a b : ℕ) := F a b 0 - B a b

variable {a b c : ℕ}

theorem F_step (ab : b ≤ a) (bc : c ≤ b) :
    F a b c = 1+X*(F (a+1) b c + F a (b+1) c + F a b (c+1)) := by
  let p := a-b
  let q := b-c
  unfold F
  rw [show a+1-b = p+1 by unfold p; omega,
      show b+1-c = q+1 by unfold q; omega,
      show a+1+1-b = p+1+1 by unfold p; omega,
      show b+1+1-c = q+1+1 by unfold q; omega,
      Nat.add_sub_add_right,Nat.add_sub_add_right]
  simp only [pow_succ]
  linear_combination jeq - J*(t^p+t^q-t*t^p*t^q)*teq

theorem B_step (ab : b ≤ a) : B a b = 1+X*(B (a+1) b + B a (b+1)) := by
  unfold B
  rw [show a+1-b = a-b+1 by omega,
      show a+1+1-b = a-b+1+1 by omega,
      Nat.add_sub_add_right]
  simp only [pow_succ]
  linear_combination keq - K*s^(a-b)*seq

theorem E_step (ab : b ≤ a) :
    E a b = X*(E (a+1) b + E a (b+1) + F a b 1) := by
  unfold E
  rw [F_step ab (Nat.zero_le _),B_step ab]
  ring

theorem F_out (bad : a < b ∨ b < c) : F a b c = 0 := by
  unfold F
  rcases bad with ab|bc
  · simp [show a+1-b=0 by omega]
  · simp [show b+1-c=0 by omega]

theorem E_out (bad : a < b) : E a b = 0 := by
  rw [E,F_out (.inl bad),B]
  simp [show a+1-b=0 by omega]

/-- The states (a+1,0,1), with a single c before the first b. -/
def waiting (a : ℕ) := X*J*(1-t)*(R-t^(a+1)*L)

/-- Extra suffixes in states (a+1,0,0) for which c precedes b. -/
def early (a : ℕ) := X^2*J*(1-t)*(R^2-t^(a+1)*L^2)

theorem waiting_step (a : ℕ) :
    waiting a = X*(waiting (a+1) + F (a+1) 1 1) := by
  unfold waiting F
  rw [Nat.add_sub_cancel,show 1+1-1=1 by decide,pow_one,pow_succ t (a+1)]
  linear_combination X*J*(1-t)*req - X*J*(1-t)*t^(a+1)*leq

theorem early_step (a : ℕ) : early a = X*(early (a+1) + waiting a) := by
  unfold early waiting
  rw [pow_succ t (a+1)]
  linear_combination X^2*J*(1-t)*R*req - X^2*J*(1-t)*t^(a+1)*L*leq

theorem first_step (a : ℕ) :
    E (a+1) 0 + early a =
      X*((E (a+2) 0 + early (a+1)) + E (a+1) 1 + waiting a) := by
  rw [E_step (Nat.zero_le _),F_out (.inr (by decide)),early_step a]
  ring

end TernaryPrefixes
