/-
Rows d of OEIS A137634. Row 2 is A137637.
All weights are zero when either lower factorial index is negative.
-/
import BinomialSupport

set_option autoImplicit false
namespace Mathar.A137637
open BinomialSupport Finset

def term (d n k : ℕ) := (2*k+d).choose k * (2*k+d).choose (n-k)
def row (d n : ℕ) := ∑ k ∈ range (n+1), term d n k
def a := row 2

theorem padded_formula (d n k : ℕ) :
    padded (term d) n k = fac (2*k+d)^2 * rf k * rf (k+d:ℕ) * rf ((n:ℤ)-k)
      * rf (3*(k:ℤ)+d-n) := by
  rw [padded]
  split
  · rename_i hk
    rw [term,Nat.cast_mul,choose_rf,choose_rf,
      show ((2*k+d:ℕ):ℤ)-k=↑(k+d:ℕ) by omega,
      show ((2*k+d:ℕ):ℤ)-(↑(n-k:ℕ))=3*(k:ℤ)+d-n by omega,Nat.cast_sub hk]
    ring
  · rw [rf_neg (z:=(n:ℤ)-k) (by omega),mul_zero,zero_mul]

def base (d g n k : ℕ) : ℚ :=
  fac (2*k+d)^2 * rf k * rf (k+d:ℕ) * rf ((n:ℤ)-k) * rf (3*(k:ℤ)+d+g-n)

def factor (d g i : ℕ) (n k : ℚ) :=
  down (n-k) i * down (3*k+d+g-n) (g-i)

variable {g i n : ℕ}

theorem padded_factor (d : ℕ) (hg : g≤n) (hi : i≤g) (k : ℕ) :
    padded (term d) (n-i) k = base d g n k * factor d g i n k := by
  rw [padded_formula,
    show (↑(n-i:ℕ):ℤ)-k=(n:ℤ)-k-i by omega,
    show 3*(k:ℤ)+d-↑(n-i:ℕ)=3*(k:ℤ)+d+g-n-↑(g-i:ℕ) by omega,
    rf_drop,rf_drop (3*(k:ℤ)+d+g-n) (g-i)]
  unfold base factor
  push_cast
  ring

theorem sum_factor (d : ℕ) (hg : g≤n) (hi : i≤g) :
    (row d (n-i):ℚ) = ∑ k ∈ range (n+1), base d g n k * factor d g i n k := by
  unfold row
  rw [sum_padded _ (show n-i≤n by omega)]
  exact sum_congr rfl fun k _ => padded_factor d hg hi k

def enter (d g : ℕ) (n k : ℚ) := k*(k+d)*down (3*k+d+g-n) 3
def leave (d : ℕ) (n k : ℚ) := (2*k+d+1)^2*(2*k+d+2)^2*(n-k)

theorem base_step (d g n k : ℕ) :
    enter d g n ((k:ℚ)+1)*base d g n (k+1) = leave d n k * base d g n k := by
  unfold base enter leave
  rw [show 2*(k+1)+d=2*k+d+1+1 by omega,fac_add,fac_add,
    show k+1+d=k+d+1 by omega,
    show (n:ℤ)-↑(k+1:ℕ)=(n:ℤ)-k-1 by omega,rf_step]
  have hk := rf_push k
  have hd := rf_push (k+d)
  have hz := rf_drop (3*(↑(k+1:ℕ):ℤ)+d+g-n) 3
  rw [show 3*(↑(k+1:ℕ):ℤ)+d+g-n-↑(3:ℕ)=3*(k:ℤ)+d+g-n by omega] at hz
  rw [← hk,← hd,hz]
  push_cast
  ring

def flux (d g n : ℕ) (p : ℚ → ℚ) (k : ℕ) :=
  enter d g n k * base d g n k * p k

theorem telescope (d g n : ℕ) (p : ℚ → ℚ) :
    ∑ k ∈ range (n+1), base d g n k *
        (leave d n k*p (k+1) - enter d g n k*p k) = 0 := by
  have start : flux d g n p 0=0 := by simp [flux,enter]
  have finish : flux d g n p (n+1)=0 := by
    unfold flux base
    rw [rf_neg (z:=(n:ℤ)-↑(n+1:ℕ)) (by omega)]
    ring
  rw [← cancel_differences _ n start finish]
  apply sum_congr rfl
  intro k _
  unfold flux
  rw [Nat.cast_succ,base_step]
  ring

end Mathar.A137637
