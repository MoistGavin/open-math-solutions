/-
Exact-size prime supports in OEIS A400042.

Primes are indexed starting with P 0 = 2.  The inequality in Good
is strict, the number of allowed primes is exact, and 1 is smooth
for any set of primes.  No monotonicity of Good is assumed.
-/
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
namespace PrimeSupport
open Finset

def Good (n r : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Icc 1 n → #A = n.primeCounting + 1 →
    ∃ S : Finset ℕ, #S = r ∧ (∀ p ∈ S, Nat.Prime p) ∧
      r < #(A.filter fun x => x.primeFactors ⊆ S)

noncomputable def value (n : ℕ) : ℕ := sInf {r | Good n r}

theorem value_le {n r : ℕ} (h : Good n r) : value n ≤ r := Nat.sInf_le h

theorem good_value (n : ℕ) : Good n (value n) := by
  have h : Good n n.primeCounting := by
    intro A hA hcard
    refine ⟨n.primesLE, Nat.primesLE_card_eq_primeCounting n,
      fun _ hp => (Nat.mem_primesLE.mp hp).2, ?_⟩
    have hall (x) (hx : x ∈ A) : x.primeFactors ⊆ n.primesLE := by
      intro p hp
      exact Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (hA hx)).2,
          Nat.prime_of_mem_primeFactors hp⟩
    rw [filter_eq_self.mpr hall, hcard]
    exact Nat.lt_succ_self _
  exact Nat.sInf_mem (s := {r | Good n r}) ⟨n.primeCounting, h⟩

noncomputable def P := Nat.nth Nat.Prime

theorem primeP (a : ℕ) : Nat.Prime (P a) := Nat.prime_nth_prime a

theorem monoP : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem P_le_iff (a n : ℕ) : P a ≤ n ↔ a < n.primeCounting := by
  change P a ≤ n ↔ a < Nat.count Nat.Prime (n+1)
  rw [← not_le (a := Nat.count Nat.Prime (n+1)),
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime]
  change P a ≤ n ↔ ¬ n+1 ≤ P a
  omega

theorem P0 : P 0 = 2 := Nat.nth_prime_zero_eq_two
theorem P1 : P 1 = 3 := Nat.nth_prime_one_eq_three
theorem P2 : P 2 = 5 := Nat.nth_prime_two_eq_five
theorem P3 : P 3 = 7 := Nat.nth_prime_three_eq_seven
theorem P4 : P 4 = 11 := Nat.nth_prime_four_eq_eleven

/-- All distinct complementary index pairs on the first t primes fit. -/
def Fits (n t : ℕ) : Prop :=
  ∀ a b : ℕ, a < b → a + b + 1 = t → P a * P b ≤ n

theorem Fits.product {n t : ℕ} (h : Fits n t) {a b : ℕ} (hab : a < b)
    (hle : a + b < t) : P a * P b ≤ n := by
  have he : b ≤ t - a - 1 := by omega
  exact (Nat.mul_le_mul_left (P a) (monoP.monotone he)).trans (h a _ (hab.trans_le he) (by omega))

theorem Fits.mono {n n' t t' : ℕ} (h : Fits n t) (hn : n ≤ n') (ht : t' ≤ t) :
    Fits n' t' := by
  intro a b hab hsum
  exact (h.product hab (by omega)).trans hn

theorem Fits.prime_count {n t : ℕ} (h : Fits n t) (ht : 2 ≤ t) :
    t ≤ n.primeCounting := by
  have hlast := h 0 (t-1) (by omega) (by omega)
  rw [P0] at hlast
  have hle := (P_le_iff (t-1) n).mp (by omega)
  omega

theorem Fits.sqrt_bound {n t : ℕ} (h : Fits n t) : t ≤ 2 * n.sqrt.primeCounting + 1 := by
  let a := n.sqrt.primeCounting
  have hbig : n.sqrt + 1 ≤ P a := by
    have : ¬ P a ≤ n.sqrt := by rw [P_le_iff]; exact Nat.lt_irrefl a
    omega
  by_contra! ht
  have hprod := h.product (Nat.lt_succ_self a) (by dsimp [a]; omega)
  have hbig' : n.sqrt + 1 ≤ P (a+1) := hbig.trans (monoP.monotone (by omega))
  exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hbig hbig').trans hprod)

/-- The first sum of distinct prime indices whose product exceeds n. -/
def Obstruction (n r : ℕ) : Prop :=
  ∃ a b : ℕ, a < b ∧ a+b = r ∧ n < P a * P b

theorem obstruction_exists (n : ℕ) : ∃ r, Obstruction n r := by
  refine ⟨0+(n+1), 0, n+1, by omega, rfl, ?_⟩
  have h : n+1+2 ≤ P (n+1) := Nat.add_two_le_nth_prime _
  rw [P0]
  omega

open scoped Classical in
noncomputable def threshold (n : ℕ) := Nat.find (obstruction_exists n)

theorem threshold_spec (n : ℕ) : Obstruction n (threshold n) := by
  classical
  exact Nat.find_spec (obstruction_exists n)

theorem threshold_le {n r : ℕ} (h : Obstruction n r) : threshold n ≤ r := by
  classical
  exact Nat.find_min' (obstruction_exists n) h

theorem fits_iff (n t : ℕ) : Fits n t ↔ t ≤ threshold n := by
  constructor
  · intro h
    obtain ⟨a,b,hab,hsum,hlarge⟩ := threshold_spec n
    exact le_of_not_gt fun hgt => hlarge.not_ge (h.product hab (by omega))
  · intro h a b hab hsum
    by_contra! hgt
    have ht := threshold_le (n := n) (r := a+b) ⟨a,b,hab,rfl,hgt⟩
    omega

theorem fits_threshold (n : ℕ) : Fits n (threshold n) := (fits_iff n _).mpr le_rfl

theorem threshold_pos (n : ℕ) : 1 ≤ threshold n := by
  rw [← fits_iff]
  intro a b hab hsum
  omega

end PrimeSupport
