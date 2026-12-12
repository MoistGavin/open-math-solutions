/-
The original finite sum for A137644 and its common factorial weight.
The order g of the recurrence and the weight v per index are arbitrary.
-/
import BinomialSupport

set_option autoImplicit false
namespace Mathar.A137644
open BinomialSupport Finset

def term (n k : ℕ) := (n+k).choose k * (n+k).choose (n-k)
def a (n : ℕ) := ∑ k ∈ range (n+1), term n k

def weighted (v : ℚ) (n : ℕ) := ∑ k ∈ range (n+1), v^k * (term n k:ℚ)

theorem weighted_one (n : ℕ) : weighted 1 n = a n := by
  simp [a,weighted]

theorem padded_formula (n k : ℕ) :
    padded term n k = fac (n+k)^2 * rf k * rf (2*k:ℕ) * rf n * rf ((n:ℤ)-k) := by
  rw [padded]
  split
  · rename_i hk
    rw [term,Nat.cast_mul,choose_rf,choose_rf,
      show ((n+k:ℕ):ℤ)-k=n by omega,show ((n+k:ℕ):ℤ)-(↑(n-k:ℕ))=↑(2*k:ℕ) by omega,
      Nat.cast_sub hk]
    ring
  · rw [rf_neg (z:=(n:ℤ)-k) (by omega),mul_zero]

def base (g n k : ℕ) : ℚ :=
  fac (n-g+k)^2 * rf k * rf (2*k:ℕ) * rf n * rf ((n:ℤ)-k)

def factor (g i : ℕ) (n k : ℚ) :=
  down n i * down (n-k) i * (down (n+k-i) (g-i))^2

variable {g i n : ℕ}

theorem padded_factor (hg : g≤n) (hi : i≤g) (k : ℕ) :
    padded term (n-i) k = base g n k * factor g i n k := by
  rw [padded_formula,fac_drop (n-i+k) (g-i) (by omega),
    show n-i+k-(g-i)=n-g+k by omega,
    Nat.cast_sub (le_trans hi hg),rf_drop,
    show (n:ℤ)-i-k=(n:ℤ)-k-i by omega,rf_drop]
  unfold base factor
  push_cast [Nat.cast_sub (le_trans hi hg)]
  rw [show (n:ℚ)-i+k=n+k-i by ring]
  ring

theorem sum_factor (v : ℚ) (hg : g≤n) (hi : i≤g) :
    weighted v (n-i) = ∑ k ∈ range (n+1), v^k * base g n k * factor g i n k := by
  unfold weighted
  calc
    _ = ∑ k ∈ range (n-i+1), v^k * base g n k * factor g i n k := by
      apply sum_congr rfl
      intro k hk
      rw [mul_assoc,← padded_factor hg hi,padded,if_pos (Nat.le_of_lt_succ (mem_range.mp hk))]
    _ = _ := sum_subset (range_mono (by omega)) (by
      intro k _ hk
      rw [mem_range] at hk
      rw [mul_assoc,← padded_factor hg hi,padded,if_neg (by omega),mul_zero])

def enter (k : ℚ) := 2*k^2*(2*k-1)
def leave (g : ℕ) (n k : ℚ) := (n+k+1-g)^2*(n-k)

theorem base_step (hg : g≤n) (k : ℕ) :
    enter ((k:ℚ)+1)*base g n (k+1) = leave g n k * base g n k := by
  unfold base enter leave
  rw [← Nat.add_assoc,fac_add,show 2*(k+1)=2*k+2 by omega,
    show (n:ℤ)-↑(k+1:ℕ)=(n:ℤ)-k-1 by omega,rf_step]
  have hk := rf_push k
  have h2 := rf_push_two (2*k)
  rw [← hk,← h2]
  push_cast [Nat.cast_sub hg]
  ring

def flux (v : ℚ) (g n : ℕ) (p : ℚ → ℚ) (k : ℕ) :=
  v^k * (enter k * base g n k) * p k

theorem telescope (v : ℚ) (hg : g≤n) (p : ℚ → ℚ) :
    ∑ k ∈ range (n+1), v^k * base g n k *
        (v*leave g n k*p (k+1) - enter k*p k) = 0 := by
  have start : flux v g n p 0=0 := by simp [flux,enter]
  have finish : flux v g n p (n+1)=0 := by
    unfold flux base
    rw [rf_neg (z:=(n:ℤ)-↑(n+1:ℕ)) (by omega)]
    ring
  rw [← cancel_differences _ n start finish]
  apply sum_congr rfl
  intro k _
  unfold flux
  rw [pow_succ,Nat.cast_succ,base_step hg]
  ring

end Mathar.A137644
