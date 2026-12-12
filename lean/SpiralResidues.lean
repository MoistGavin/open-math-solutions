/-
Closed counts for a residue class on a side and for a pair of
residue classes in the triangular range 1 ≤ t ≤ s ≤ R.
-/
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic

set_option autoImplicit false
namespace EisensteinSpiral

def delay (d : ℕ) (a : ℤ) := ((-a) % (d:ℤ)).toNat

/-- Count of integers 1 ≤ j ≤ k congruent to a modulo d. -/
def hits (d : ℕ) (a : ℤ) (k : ℕ) := (k + delay d a) / d

/-- Only the ring with the indicated first residue contributes this side. -/
def strip (d : ℕ) (a b : ℤ) (r j : ℕ) :=
  if (r:ℤ) ≡ a [ZMOD d] then hits d b j else 0

/-- Count in 1 ≤ t ≤ s ≤ R when s and t have residues a and b. -/
def triangle (d : ℕ) (a b : ℤ) (R : ℕ) :=
  (hits d a R).choose 2 + if delay d a ≤ delay d b then hits d a R else 0

variable {d : ℕ} (hd : 0 < d)

include hd

theorem delay_lt (a : ℤ) : delay d a < d := by
  have := Int.emod_lt_of_pos (-a) (show 0 < (d:ℤ) by omega)
  unfold delay
  omega

theorem delay_cong (a : ℤ) : (delay d a : ℤ) ≡ -a [ZMOD d] := by
  rw [delay,Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  exact Int.mod_modEq _ _

theorem delay_dvd (a : ℤ) (k : ℕ) : d ∣ k + delay d a ↔ (k:ℤ) ≡ a [ZMOD d] := by
  rw [← Int.natCast_dvd_natCast,Nat.cast_add,← Int.modEq_zero_iff_dvd]
  have h := (delay_cong hd a).add_left (k:ℤ)
  rw [← sub_eq_add_neg] at h
  constructor
  · intro e
    have f := h.symm.trans e
    rw [Int.modEq_iff_dvd,zero_sub,neg_sub,← Int.modEq_iff_dvd] at f
    exact f
  · intro e
    have f := e.sub_right a
    rw [sub_self] at f
    exact h.trans f

theorem hits_zero (a : ℤ) : hits d a 0 = 0 := by
  rw [hits,zero_add,Nat.div_eq_of_lt (delay_lt hd a)]

theorem hits_succ (a : ℤ) (k : ℕ) :
    hits d a (k+1) = hits d a k + if (↑(k+1):ℤ) ≡ a [ZMOD d] then 1 else 0 := by
  unfold hits
  rw [show k+1+delay d a = k+delay d a+1 by omega,Nat.succ_div]
  simp only [← delay_dvd hd a (k+1),show k+1+delay d a = k+delay d a+1 by omega]

theorem hits_pair {a : ℤ} (b : ℤ) {k : ℕ} (h : (↑(k+1):ℤ) ≡ a [ZMOD d]) :
    hits d b (k+1) = hits d a k + if delay d a ≤ delay d b then 1 else 0 := by
  have hh := Nat.div_mul_cancel ((delay_dvd hd a (k+1)).mpr h)
  change hits d a (k+1) * d = k+1+delay d a at hh
  rw [hits_succ hd,if_pos h,add_mul,one_mul] at hh
  have ha := delay_lt hd a
  have hb := delay_lt hd b
  unfold hits at hh ⊢
  split
  · apply Nat.div_eq_of_lt_le <;> simp only [add_mul,one_mul] <;> omega
  · apply Nat.div_eq_of_lt_le <;> simp only [add_mul,one_mul,add_zero] <;> omega

theorem strip_zero (a b : ℤ) (r : ℕ) : strip d a b r 0 = 0 := by
  simp [strip,hits_zero hd]

theorem strip_succ (a b : ℤ) (r j : ℕ) :
    strip d a b r (j+1) = strip d a b r j +
      if (r:ℤ) ≡ a [ZMOD d] ∧ (↑(j+1):ℤ) ≡ b [ZMOD d] then 1 else 0 := by
  by_cases h : (r:ℤ) ≡ a [ZMOD d] <;> simp only [strip,hits_succ hd,h]
  · simp
  · simp

theorem triangle_zero (a b : ℤ) : triangle d a b 0 = 0 := by
  simp [triangle,hits_zero hd]

theorem triangle_succ (a b : ℤ) (r : ℕ) :
    triangle d a b (r+1) = triangle d a b r + strip d a b (r+1) (r+1) := by
  unfold triangle strip
  rw [hits_succ hd]
  by_cases h : (↑(r+1):ℤ) ≡ a [ZMOD d]
  · rw [if_pos h,if_pos h,hits_pair hd b h]
    rw [show (hits d a r+1).choose 2 = hits d a r + (hits d a r).choose 2 by
      simpa using Nat.choose_succ_succ (hits d a r) 1]
    split <;> omega
  · simp only [if_neg h,add_zero]

end EisensteinSpiral
