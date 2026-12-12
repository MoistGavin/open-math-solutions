/-
Ordinary generating functions over the integers. The denominator has
constant coefficient one, so its formal inverse exists over ℤ.
-/
import DiamondPeriodic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.NormNum

set_option autoImplicit false
noncomputable section

namespace DiamondNet
open PowerSeries

def series (g : Stack) : ℤ⟦X⟧ := PowerSeries.mk fun n => (coord g n : ℤ)

def denom (p : ℕ) : ℤ⟦X⟧ := (1-X)^2*(1-X^p)

def polynomial : List ℤ → ℤ⟦X⟧
  | [] => 0
  | a::as => C a + polynomial as * X

theorem coeff_polynomial (n : ℕ) (L : List ℤ) :
    coeff n (polynomial L) = L[n]?.getD 0 := by
  induction L generalizing n with
  | nil => simp [polynomial]
  | cons x l ih =>
    cases n with
    | zero => simp [polynomial]
    | succ n => rw [polynomial,map_add,coeff_C,coeff_succ_mul_X,ih]; simp

def lag (g : Stack) (n d : ℕ) : ℤ :=
  if d ≤ n then (formula g (n-d) : ℤ) else 0

def delta (g : Stack) (p n : ℕ) : ℤ :=
  lag g n 0 - 2*lag g n 1 + lag g n 2 - lag g n p +
    2*lag g n (p+1) - lag g n (p+2)

theorem coeff_reduced (g : Stack) (p n : ℕ) :
    coeff n (series g * denom p) = delta g p n := by
  have h (F : ℤ⟦X⟧) : F * denom p =
      F * X^0 - C 2 * (F * X^1) + F * X^2 - F * X^p +
        C 2 * (F * X^(p+1)) - F * X^(p+2) := by
    unfold denom
    rw [map_ofNat, pow_add, pow_add]
    ring
  rw [h]
  simp only [map_add,map_sub,coeff_C_mul,coeff_mul_X_pow',series,
    coeff_mk,coordination,delta,lag]

theorem Repeat.delta_zero {g : Stack} {b : ℕ} (h : Repeat g b) {n : ℕ}
    (hn : 4*b+3 ≤ n) : delta g (4*b) n = 0 := by
  have hr := h.recurrence (m:=n-(4*b+2)) (by omega)
  rw [show n-(4*b+2)+2+4*b=n by omega,show n-(4*b+2)+4*b=n-2 by omega,
    show n-(4*b+2)+1+4*b=n-1 by omega,show n-(4*b+2)+2=n-4*b by omega,
    show n-(4*b+2)+1=n-(4*b+1) by omega] at hr
  simp only [coordination] at hr
  simp only [delta,lag,if_pos (show 0 ≤ n by omega),if_pos (show 1 ≤ n by omega),
    if_pos (show 2 ≤ n by omega),if_pos (show 4*b ≤ n by omega),
    if_pos (show 4*b+1 ≤ n by omega),if_pos (show 4*b+2 ≤ n by omega),
    Nat.sub_zero]
  omega

theorem Repeat.gf {g : Stack} {b : ℕ} (h : Repeat g b) (hb : 0 < b)
    (L : List ℤ) (hl : L.length = 4*b+3)
    (hc : ∀ i : Fin (4*b+3), delta g (4*b) i.val = L[i.val]?.getD 0) :
    series g = polynomial L * invOfUnit (denom (4*b)) 1 := by
  have hp : series g * denom (4*b) = polynomial L := by
    apply PowerSeries.ext
    intro n
    rw [coeff_reduced,coeff_polynomial]
    by_cases hn : n < 4*b+3
    · exact hc ⟨n,hn⟩
    · rw [h.delta_zero (by omega),List.getElem?_eq_none (by omega)]
      rfl
  have hd : constantCoeff (denom (4*b)) = ((1 : ℤˣ) : ℤ) := by
    simp [denom,zero_pow (show 4*b ≠ 0 by omega)]
  rw [← hp, mul_assoc, mul_invOfUnit _ _ hd, mul_one]

set_option maxRecDepth 4096 in
theorem gf4 :
    series net4 = (1 + 2*X + 5*X^2 + 4*X^3 + 6*X^4 + 6*X^5 +
      6*X^6 + 4*X^7 + 5*X^8 + 2*X^9 + X^10) * invOfUnit (denom 8) 1 := by
  rw [rep4.gf (by decide) [1,2,5,4,6,6,6,4,5,2,1] rfl (by decide)]
  congr 1
  norm_num [polynomial]
  ring

set_option maxRecDepth 4096 in
theorem gf6h :
    series net6h = (1 + 2*X + 5*X^2 + 4*X^3 + 6*X^4 + 4*X^5 + 6*X^6 +
      7*X^7 + 6*X^8 + 4*X^9 + 6*X^10 + 4*X^11 + 5*X^12 + 2*X^13 + X^14) *
      invOfUnit (denom 12) 1 := by
  rw [rep6h.gf (by decide) [1,2,5,4,6,4,6,7,6,4,6,4,5,2,1] rfl (by decide)]
  congr 1
  norm_num [polynomial]
  ring

set_option maxRecDepth 4096 in
/-- Baker's empirical ordinary generating function on the 6H cubic site
whose three oblique bonds end in a hexagonal layer. -/
theorem a403291 :
    series net6c = (1 + 2*X + 5*X^2 + 5*X^3 + 5*X^4 + 5*X^5 + 7*X^6 +
      3*X^7 + 7*X^8 + 5*X^9 + 5*X^10 + 5*X^11 + 5*X^12 + 2*X^13 + X^14) *
      invOfUnit ((1-X)^2 * (1-X^12)) 1 := by
  rw [rep6c.gf (by decide) [1,2,5,5,5,5,7,3,7,5,5,5,5,2,1] rfl (by decide)]
  change _ * invOfUnit (denom 12) 1 = _ * invOfUnit (denom 12) 1
  congr 1
  norm_num [polynomial]
  ring

end DiamondNet
