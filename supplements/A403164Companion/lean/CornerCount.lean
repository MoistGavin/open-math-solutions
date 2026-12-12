import Corner
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Choose.Basic

/-!
An exact ballot-number formula for the corners in the decomposition of A403164.
-/
namespace IncCycles.Corner

private def points {p q z : ℕ} (c : Corner p q z) : Set (Fin (p+q+z) × Fin (p+q+z)) :=
  {r | c.dot r.1.val r.2.val}

noncomputable instance (p q z : ℕ) : Fintype (Corner p q z) := by
  refine Fintype.ofInjective points ?_
  intro c d h
  apply ext
  intro x y
  constructor
  · intro k
    let r : Fin (p+q+z) × Fin (p+q+z) :=
      (⟨x,(c.cols x).mpr ⟨y,k⟩⟩, ⟨y,(c.rows y).mpr ⟨x,k⟩⟩)
    have hr : r ∈ points c := k
    rw [h] at hr
    exact hr
  · intro k
    let r : Fin (p+q+z) × Fin (p+q+z) :=
      (⟨x,(d.cols x).mpr ⟨y,k⟩⟩, ⟨y,(d.rows y).mpr ⟨x,k⟩⟩)
    have hr : r ∈ points d := k
    rw [← h] at hr
    exact hr

noncomputable def K (p q z : ℕ) : ℕ := Fintype.card (Corner p q z)

theorem symmetric (p q z : ℕ) : K p q z = K q p z :=
  Fintype.card_congr (symmetry p q z)

theorem base (p q : ℕ) : K p q 0 = 1 := by
  have aux (a b : ℕ) : K a b 0 = K 0 b 0 := by
    induction a with
    | zero => rfl
    | succ a ih => exact (Fintype.card_congr (eraseBase a b)).trans ih
  rw [aux p q, symmetric 0 q, aux q 0]
  exact (Fintype.card_congr emptyEquiv).trans (Fintype.card_fin 1)

theorem step (p q z : ℕ) :
    K (p+1) q (z+1) = K p q (z+1) + K (p+1) (q+1) z :=
  (Fintype.card_congr (splitEquiv p q z)).trans Fintype.card_sum

/-- The formula in additive form avoids truncated subtraction. -/
theorem ballot_add (p q z : ℕ) :
    K p q z + (2*z+(p+q)).choose (z+(p+q)+1) = (2*z+(p+q)).choose z := by
  induction z generalizing p q with
  | zero =>
    rw [base, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_zero_right]
  | succ z ih =>
    have initial : K 0 0 (z+1) + (2*(z+1)).choose (z+2) = (2*(z+1)).choose (z+1) := by
      have ha := ih 1 0
      simp only [Nat.add_zero] at ha
      rw [show K 0 0 (z+1) = K 1 0 z from Fintype.card_congr (markMin z),
        show 2*(z+1)=2*z+1+1 by omega, Nat.choose_succ_succ' (2*z+1) (z+1), Nat.choose_succ_succ' (2*z+1) z]
      omega
    have advance (a b : ℕ)
        (ha : K a b (z+1) + (2*(z+1)+(a+b)).choose (z+1+(a+b)+1) =
          (2*(z+1)+(a+b)).choose (z+1)) :
        K (a+1) b (z+1) + (2*(z+1)+(a+1+b)).choose (z+1+(a+1+b)+1) =
          (2*(z+1)+(a+1+b)).choose (z+1) := by
      have hb := ih (a+1) (b+1)
      rw [step, show 2*(z+1)+(a+1+b)=2*(z+1)+(a+b)+1 by omega,
        show z+1+(a+1+b)+1=z+1+(a+b)+1+1 by omega, Nat.choose_succ_succ',
        Nat.choose_succ_succ' (2*(z+1)+(a+b)) z]
      rw [show 2*z+(a+1+(b+1))=2*(z+1)+(a+b) by omega,
        show z+(a+1+(b+1))+1=z+1+(a+b)+1+1 by omega] at hb
      omega
    induction p with
    | zero =>
      rw [symmetric 0 q, Nat.zero_add]
      induction q with
      | zero => exact initial
      | succ q hq =>
        simpa only [Nat.add_zero] using advance q 0 hq
    | succ p hp => exact advance p q hp

theorem ballot (p q z : ℕ) :
    Fintype.card (Corner p q z) =
      (2*z+(p+q)).choose z - (2*z+(p+q)).choose (z+(p+q)+1) := by
  rw [← ballot_add, Nat.add_sub_cancel]
  rfl

end IncCycles.Corner
