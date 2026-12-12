import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Basic

namespace IncCycles
variable {α : Type*} [LinearOrder α]

/-- One-line 123 avoidance. -/
def Avoids (σ : Equiv.Perm α) : Prop :=
  ∀ i j k, i < j → j < k → σ i < σ j → σ j < σ k → False

/-- An increasing 3-cycle specified by its least, middle and greatest labels. -/
structure Triangle (σ : Equiv.Perm α) (a b c : α) : Prop where
  ab : a < b
  bc : b < c
  first : σ a = b
  second : σ b = c
  last : σ c = a

end IncCycles
