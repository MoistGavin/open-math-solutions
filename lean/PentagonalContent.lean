/-
A common divisor problem for the weighted pentagonal series.
Source question: Karan Sharma, OEIS A403338, 8 December 2026.
See https://oeis.org/A403338 and https://doi.org/10.1017/S0017089502001076.
Lean 4.33.1. The public results are exact_content and a403338 below.
-/

import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section
open PowerSeries PowerSeries.WithPiTopology
namespace PentagonalContent

/- Coefficient-wise specification on the support of Euler's pentagonal series. -/
open Classical in
def weighted (r : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n =>
  if h : ∃ k : ℤ, pentagonal k = n then
    (Int.negOnePow h.choose : ℤ) * ((1 - 6 * h.choose)^2)^r
  else 0

theorem coeff_weighted (r : ℕ) (k : ℤ) :
    coeff (pentagonal k) (weighted r) =
      (Int.negOnePow k : ℤ) * ((1 - 6*k)^2)^r := by
  simp [weighted]

theorem off_support (r n : ℕ) (h : n ∉ Set.range pentagonal) :
    coeff n (weighted r) = 0 := by
  rw [weighted, coeff_mk, dif_neg (show ¬ ∃ k, pentagonal k = n from h)]

/-- The literal bilateral numerator, including both signs of the integer index. -/
theorem weighted_hasSum (r : ℕ) :
    HasSum (fun k : ℤ => C ((-1) ^ k.natAbs * (6*k+1)^(2*r) : ℤ) *
        (X : ℤ⟦X⟧) ^ (k * (3*k+1) / 2).toNat) (weighted r) := by
  have h := (pentagonal_injective.hasSum_iff (f := fun n =>
    monomial n (coeff n (weighted r))) (a := weighted r)
    (by intro n hn; rw [off_support r n hn, map_zero])).mpr
      (hasSum_of_monomials_self (weighted r))
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  convert h using 1
  funext k
  simp only [Function.comp_apply, Equiv.neg_apply, coeff_weighted, Int.negOnePow_neg,
    monomial_eq_C_mul_X_pow, pow_mul]
  have hs : (Int.negOnePow k : ℤ) = (-1) ^ k.natAbs := by
    simpa only [Int.cast_id] using Int.coe_negOnePow ℤ k
  rw [pentagonal_neg, hs, show 1 - 6 * -k = 6*k+1 by ring]

def euler : ℤ⟦X⟧ := ∏' n : ℕ, (1 - X ^ (n+1) : ℤ⟦X⟧)

theorem euler_eq : euler = pentagonalSeries ℤ := tprod_one_sub_X_pow ℤ

theorem euler_const : constantCoeff euler = (1 : ℤˣ) := by
  rw [← coeff_zero_eq_constantCoeff_apply, euler_eq, show 0 = pentagonal 0 by decide,
    coeff_pentagonalSeries_pentagonal, Int.negOnePow_zero, Int.cast_id]

/-- Division in integral formal series, using the unit constant coefficient. -/
def quotient (r : ℕ) : ℤ⟦X⟧ := weighted r * invOfUnit euler 1

theorem quotient_spec (r : ℕ) : quotient r * euler = weighted r := by
  rw [quotient, mul_assoc, invOfUnit_mul euler 1 euler_const, mul_one]

theorem quotient_const (r : ℕ) : coeff 0 (quotient r) = 1 := by
  have h := congrArg constantCoeff (quotient_spec r)
  rw [map_mul, euler_const, Units.val_one, mul_one,
    ← coeff_zero_eq_constantCoeff_apply (weighted r), show 0 = pentagonal 0 by decide,
    coeff_weighted] at h
  simpa [coeff_zero_eq_constantCoeff_apply] using h

private def dividesSeries (d : ℕ) (F : ℤ⟦X⟧) := ∀ n, (d : ℤ) ∣ coeff n F

private theorem mul_preserves {d : ℕ} {F : ℤ⟦X⟧} (h : dividesSeries d F) (G : ℤ⟦X⟧) :
    dividesSeries d (F * G) := by
  intro n
  rw [coeff_mul]
  exact Finset.dvd_sum (fun x _ => dvd_mul_of_dvd_left (h x.1) _)

/-- An integral unit preserves the ideal of common divisors of the coefficients. -/
theorem content_iff (r d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n (quotient r)) ↔
    (∀ k : ℤ, (d : ℤ) ∣ ((1-6*k)^2)^r - 1) := by
  have eq : (quotient r - 1) * euler = weighted r - euler := by
    rw [sub_mul, quotient_spec, one_mul]
  have lift : dividesSeries d (quotient r - 1) ↔ dividesSeries d (weighted r - euler) := by
    rw [← eq]
    constructor
    · exact fun h => mul_preserves h euler
    · intro h
      have m := mul_preserves h (invOfUnit euler 1)
      rwa [mul_assoc, mul_invOfUnit euler 1 euler_const, mul_one] at m
  have normalize : (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n (quotient r)) ↔
      dividesSeries d (quotient r - 1) := by
    constructor
    · intro h n
      by_cases hn : n = 0
      · subst n
        simp only [map_sub, quotient_const, coeff_one, if_true, sub_self, dvd_zero]
      · simpa [coeff_one, hn] using h n (Nat.pos_of_ne_zero hn)
    · intro h n hn
      simpa [coeff_one, hn.ne'] using h n
  rw [normalize, lift, euler_eq]
  constructor
  · intro h k
    have m := h (pentagonal k)
    rwa [map_sub, coeff_weighted, coeff_pentagonalSeries_pentagonal, Int.cast_id,
      ← mul_sub_one, (Int.negOnePow k).isUnit.dvd_mul_left] at m
  · intro h n
    rw [map_sub]
    by_cases hn : n ∈ Set.range pentagonal
    · obtain ⟨k, rfl⟩ := hn
      rw [coeff_weighted, coeff_pentagonalSeries_pentagonal, Int.cast_id, ← mul_sub_one]
      exact dvd_mul_of_dvd_right (h k) _
    · rw [off_support r n hn, coeff_pentagonalSeries_eq_zero ℤ hn, sub_self]
      exact dvd_zero _


/-- Only 2 and 3 need lifting. The base is 1 modulo 24. -/
private theorem lift_local (x : ℤ) (r p : ℕ) (hp : p = 2 ∨ p = 3)
    (hx : 24 ∣ x - 1) :
    emultiplicity (p : ℤ) (x ^ r - 1) = emultiplicity (p : ℤ) ((x - 1) * (r : ℤ)) := by
  rcases hp with rfl | rfl
  · have h := Int.two_pow_sub_pow' (x := x) (y := 1) r (by omega) (by omega)
    rw [one_pow] at h
    push_cast
    rw [h, emultiplicity_mul Int.prime_two]
  · have h := Int.emultiplicity_pow_sub_pow (p := 3) Nat.prime_three (by decide)
      (x := x) (y := 1) (by norm_num; omega) (by norm_num; omega) r
    rw [one_pow] at h
    rw [h, emultiplicity_mul (Nat.prime_iff_prime_int.mp Nat.prime_three),
      Int.natCast_emultiplicity]

private theorem factor24 (k : ℤ) : (24 : ℤ) ∣ (1 - 6*k)^2 - 1 := by
  use (pentagonal k : ℤ)
  linear_combination -12 * two_mul_natCast_pentagonal k

private theorem prime_support (r : ℕ) (hr : 0 < r) (p : ℕ) (hp : p.Prime)
    (h : ∀ k : ℤ, (p : ℤ) ∣ ((1-6*k)^2)^r - 1) : p = 2 ∨ p = 3 := by
  by_contra hne
  have h6 : ¬p ∣ 6 := by
    intro hm
    rw [show 6 = 2 * 3 by decide, hp.dvd_mul, Nat.dvd_prime Nat.prime_two,
      Nat.dvd_prime Nat.prime_three] at hm
    exact hne (by rcases hm with (a|a)|(a|a) <;> simp_all [hp.ne_one])
  have hc : Nat.Coprime 6 p := Nat.coprime_comm.mpr (hp.coprime_iff_not_dvd.mpr h6)
  have hb := Nat.gcd_eq_gcd_ab 6 p
  rw [hc.gcd_eq_one] at hb
  push_cast at hb
  have hz : (p : ℤ) ∣ 1-6*Nat.gcdA 6 p := ⟨Nat.gcdB 6 p, by linarith⟩
  have h1 := dvd_sub (dvd_pow (dvd_pow hz (by decide : 2 ≠ 0)) hr.ne') (h (Nat.gcdA 6 p))
  rw [sub_sub_cancel] at h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

/-- Remove the prime factors other than 2 and 3 from 24r. -/
def content (r : ℕ) : ℕ :=
  2 ^ (24*r).factorization 2 * 3 ^ (24*r).factorization 3

private theorem content_pos (r : ℕ) : 0 < content r := by
  unfold content
  positivity

private theorem content_power (r p a : ℕ) (hr : 0 < r) (hp : p = 2 ∨ p = 3) :
    p ^ a ∣ content r ↔ p ^ a ∣ 24*r := by
  have hpos := (content_pos r).ne'
  have h24 : 24*r ≠ 0 := by positivity
  have hpp : p.Prime := by rcases hp with rfl | rfl <;> decide
  rw [hpp.pow_dvd_iff_le_factorization hpos, hpp.pow_dvd_iff_le_factorization h24]
  unfold content
  rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  rcases hp with rfl | rfl <;> simp

private theorem prime_of_content {p r : ℕ} (hp : Nat.Prime p) (h : p ∣ content r) :
    p = 2 ∨ p = 3 := by
  rcases hp.dvd_mul.mp h with h|h
  · exact .inl ((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)
  · exact .inr ((Nat.dvd_prime Nat.prime_three).mp (hp.dvd_of_dvd_pow h) |>.resolve_left hp.ne_one)

/-- For every positive r, the greatest common divisor of all nonconstant
coefficients of T_(2r) divided by Euler's product is the 2,3-part of 24r. -/
theorem exact_content (r : ℕ) (hr : 0 < r) (d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n (quotient r)) ↔ d ∣ content r := by
  rw [content_iff]
  constructor
  · intro h
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpa
    by_cases ha : a = 0
    · simp [ha]
    have hpd : p ∣ d := dvd_trans (dvd_pow_self p ha) hpa
    have h23 := prime_support r hr p hp (fun k =>
      dvd_trans (Int.natCast_dvd_natCast.mpr hpd) (h k))
    rw [content_power r p a hr h23, ← Int.natCast_dvd_natCast, Nat.cast_pow,
      Nat.cast_mul, Nat.cast_ofNat, pow_dvd_iff_le_emultiplicity]
    have base := (Int.natCast_dvd_natCast.mpr hpa).trans (h 1)
    rw [Nat.cast_pow, pow_dvd_iff_le_emultiplicity, lift_local _ r p h23 (by norm_num)] at base
    norm_num at base
    exact base
  · intro hd k
    rw [Int.natCast_dvd]
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p a hp hpa
    by_cases ha : a = 0
    · simp [ha]
    have hw := hpa.trans hd
    have h23 := prime_of_content hp ((dvd_pow_self p ha).trans hw)
    have hu := (content_power r p a hr h23).mp hw
    rw [← Int.natCast_dvd, Nat.cast_pow, pow_dvd_iff_le_emultiplicity,
      lift_local _ r p h23 (factor24 k), ← pow_dvd_iff_le_emultiplicity]
    have h' := Int.natCast_dvd_natCast.mpr hu
    push_cast at h'
    exact h'.trans (mul_dvd_mul (factor24 k) dvd_rfl)

/-- The numerator in the question and the denominator's infinite product
determine the quotient uniquely over the integers. -/
theorem quotient_unique (r : ℕ) (F : ℤ⟦X⟧) (h : F * euler = weighted r) :
    F = quotient r := by
  rw [quotient, ← h, mul_assoc, mul_invOfUnit euler 1 euler_const, mul_one]

/-- OEIS A403338, with the converse for sharpness. -/
theorem a403338 (d : ℕ) :
    (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n (quotient 6)) ↔ d ∣ 144 := by
  have c : content 6 = 144 := by
    rw [content, show 24*6 = 2^4 * 3^2 by decide,
      Nat.factorization_mul (by decide) (by decide),
      Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
    norm_num
  rw [exact_content 6 (by decide), c]

theorem a403338_dvd (n : ℕ) (hn : 0 < n) : (144 : ℤ) ∣ coeff n (quotient 6) :=
  (a403338 144).mpr (dvd_refl _) n hn

/-- A version with both infinite series and no auxiliary definitions in its statement. -/
theorem a403338_literal :
    ∃! F : ℤ⟦X⟧,
      F * (∏' n : ℕ, (1 - X ^ (n+1) : ℤ⟦X⟧)) =
        ∑' k : ℤ, C ((-1) ^ k.natAbs * (6*k+1)^12 : ℤ) *
          (X : ℤ⟦X⟧) ^ (k * (3*k+1) / 2).toNat ∧
      ∀ d : ℕ, (∀ n : ℕ, 0 < n → (d : ℤ) ∣ coeff n F) ↔ d ∣ 144 := by
  have hw := (weighted_hasSum 6).tsum_eq
  rw [show (2:ℕ)*6 = 12 by decide] at hw
  simp_rw [hw]
  exact ⟨quotient 6, ⟨quotient_spec 6, a403338⟩, fun F h => quotient_unique 6 F h.1⟩

end PentagonalContent
