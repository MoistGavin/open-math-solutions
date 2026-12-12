/-
The first forbidden pair determines the least admissible support.
The few short intervals ensure the exact-cardinality construction
also works near the start of the sequence.
-/
import PrimeSupportPath
import PrimeSupportUpper
import PrimeSupportDensity
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
namespace PrimeSupport
open Finset

theorem value_initial {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 3) : value n = 0 := by
  have hπ : n.primeCounting + 1 = n := by interval_cases n <;> decide
  apply Nat.eq_zero_of_le_zero
  apply value_le
  intro A hA hc
  have heq : A = Icc 1 n := by
    apply eq_of_subset_of_card_le hA
    rw [hc, hπ, Nat.card_Icc]
    omega
  refine ⟨∅,rfl,by simp,card_pos.mpr ⟨1,mem_filter.mpr ⟨?_,by simp⟩⟩⟩
  rw [heq]
  exact mem_Icc.mpr ⟨le_rfl,by omega⟩

/-- Adjoining the square 4 to all primes gives a set avoiding 1. -/
theorem value_pos {n : ℕ} (hn : 4 ≤ n) : 1 ≤ value n := by
  by_contra! h
  have zero : value n = 0 := by omega
  have hA : insert 4 n.primesLE ⊆ Icc 1 n := by
    intro x hx
    rcases mem_insert.mp hx with he | hp
    · exact mem_Icc.mpr ⟨by omega,by omega⟩
    obtain ⟨hle,pp⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨pp.pos,hle⟩
  have h4 : 4 ∉ n.primesLE := fun hp =>
    (show ¬Nat.Prime 4 by decide) (Nat.mem_primesLE.mp hp).2
  have hc : #(insert 4 n.primesLE) = n.primeCounting + 1 := by
    rw [card_insert_of_notMem h4, Nat.primesLE_card_eq_primeCounting]
  have hg := good_value n
  rw [zero] at hg
  obtain ⟨S,hS,_,hx⟩ := hg _ hA hc
  obtain ⟨x,hm⟩ := card_pos.mp hx
  obtain ⟨hxA,hsub⟩ := mem_filter.mp hm
  rw [card_eq_zero.mp hS] at hsub
  rcases mem_insert.mp hxA with rfl | hp
  · exact notMem_empty 2 (hsub (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by decide,by decide⟩))
  have pp := (Nat.mem_primesLE.mp hp).2
  exact notMem_empty x (hsub (pp.mem_primeFactors (dvd_refl _) pp.ne_zero))

theorem good_six : Good 6 2 := by
  intro A hA hc
  have hpi : Nat.primeCounting 6 = 3 := by decide
  refine ⟨{2,3}, by decide, by decide, ?_⟩
  have hsub : A \ {5} ⊆ A.filter (fun x => x.primeFactors ⊆ ({2,3} : Finset ℕ)) := by
    intro x hx
    obtain ⟨hxA,h5⟩ := mem_sdiff.mp hx
    refine mem_filter.mpr ⟨hxA,?_⟩
    obtain ⟨hl,hu⟩ := mem_Icc.mp (hA hxA)
    intro p hp
    have hple := (Nat.le_of_mem_primeFactors hp).trans hu
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpl := hpp.two_le
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hx5 : x ≠ 5 := by simpa using h5
    interval_cases p
    · decide
    · decide
    · exact ((show ¬ Nat.Prime 4 by decide) hpp).elim
    · omega
    · exact ((show ¬ Nat.Prime 6 by decide) hpp).elim
  have hsize := card_le_card_sdiff_add_card (s := A) (t := {5})
  rw [card_singleton] at hsize
  exact lt_of_lt_of_le (by omega) (card_le_card hsub)

theorem P5 : P 5 = 13 := Nat.nth_count (show Nat.Prime 13 by decide)
theorem P6 : P 6 = 17 := Nat.nth_count (show Nat.Prime 17 by decide)

/-- Small values are given as half-open intervals of n. -/
def step (n : ℕ) :=
  if n < 6 then 1 else if n < 10 then 2 else if n < 15 then 3 else
  if n < 22 then 4 else if n < 35 then 5 else if n < 55 then 6 else 7

private theorem step_lower {n : ℕ} (hn : 4 ≤ n) : Fits n (step n) := by
  intro a b hab hsum
  have h7 : step n ≤ 7 := by unfold step; split_ifs <;> omega
  have ha : a ≤ 2 := by omega
  have hb : b ≤ 6 := by omega
  have h6 : 2 ≤ step n → 6 ≤ n := by unfold step; split_ifs <;> omega
  have h10 : 3 ≤ step n → 10 ≤ n := by unfold step; split_ifs <;> omega
  have h15 : 4 ≤ step n → 15 ≤ n := by unfold step; split_ifs <;> omega
  have h22 : 5 ≤ step n → 22 ≤ n := by unfold step; split_ifs <;> omega
  have h35 : 6 ≤ step n → 35 ≤ n := by unfold step; split_ifs <;> omega
  have h55 : 7 ≤ step n → 55 ≤ n := by unfold step; split_ifs <;> omega
  interval_cases a <;> interval_cases b <;>
    first | omega | (simp only [P0,P1,P2,P3,P4,P5,P6]; omega)

private theorem step_cut {n a b : ℕ} (hab : a < b) (heq : step n = a+b)
    (hlarge : n < P a * P b) (hπ : 2*b ≤ n.primeCounting) :
    threshold n ≤ step n ∧ Good n (step n) := by
  rw [heq]
  exact ⟨threshold_le ⟨a,b,hab,rfl,hlarge⟩, cut_upper hab hlarge hπ⟩

private theorem step_upper {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 60) :
    threshold n ≤ step n ∧ Good n (step n) := by
  have count4 : 2 ≤ n.primeCounting :=
    le_trans (show 2 ≤ Nat.primeCounting 4 by decide) (Nat.monotone_primeCounting hn)
  by_cases h6 : n < 6
  · exact step_cut (a := 0) (b := 1) (by decide) (by simp [step,h6])
      (by rw [P0,P1]; omega) count4
  by_cases he : n = 6
  · subst n
    exact ⟨threshold_le (r := 2) ⟨0,2,by decide,rfl,by rw [P0,P2]; decide⟩, good_six⟩
  have count7 : 4 ≤ n.primeCounting :=
    le_trans (show 4 ≤ Nat.primeCounting 7 by decide) (Nat.monotone_primeCounting (by omega))
  by_cases h10 : n < 10
  · exact step_cut (a := 0) (b := 2) (by decide) (by simp [step,h6,h10])
      (by rw [P0,P2]; omega) count7
  by_cases h15 : n < 15
  · exact step_cut (a := 1) (b := 2) (by decide) (by simp [step,h6,h10,h15])
      (by rw [P1,P2]; omega) count7
  have count15 : 6 ≤ n.primeCounting :=
    le_trans (show 6 ≤ Nat.primeCounting 15 by decide) (Nat.monotone_primeCounting (by omega))
  by_cases h21 : n < 21
  · exact step_cut (a := 1) (b := 3) (by decide) (by simp [step,h6,h10,h15,show n < 22 by omega])
      (by rw [P1,P3]; omega) count15
  have count21 : 8 ≤ n.primeCounting :=
    le_trans (show 8 ≤ Nat.primeCounting 21 by decide) (Nat.monotone_primeCounting (by omega))
  by_cases h22 : n < 22
  · exact step_cut (a := 0) (b := 4) (by decide) (by simp [step,h6,h10,h15,h22])
      (by rw [P0,P4]; omega) count21
  by_cases h35 : n < 35
  · exact step_cut (a := 2) (b := 3) (by decide) (by simp [step,h6,h10,h15,h22,h35])
      (by rw [P2,P3]; omega) count15
  by_cases h55 : n < 55
  · exact step_cut (a := 2) (b := 4) (by decide) (by simp [step,h6,h10,h15,h22,h35,h55])
      (by rw [P2,P4]; omega) count21
  exact step_cut (a := 3) (b := 4) (by decide) (by simp [step,h6,h10,h15,h22,h35,h55])
    (by rw [P3,P4]; omega) count21

theorem threshold_small {n : ℕ} (hn : 4 ≤ n) (hu : n ≤ 60) : threshold n = step n :=
  le_antisymm (step_upper hn hu).1 ((fits_iff n _).mp (step_lower hn))

theorem good_threshold {n : ℕ} (hn : 4 ≤ n) : Good n (threshold n) := by
  by_cases h : n ≤ 60
  · rw [threshold_small hn h]
    exact (step_upper hn h).2
  obtain ⟨a,b,hab,hsum,hlarge⟩ := threshold_spec n
  have hcnt := enough_primes (n := n) (by omega)
  have hlim := (fits_threshold n).sqrt_bound
  rw [← hsum]
  exact cut_upper hab hlarge (by omega)

/-- Exact answer for A400042 after its two initial zeroes. -/
theorem exact_value {n : ℕ} (hn : 4 ≤ n) : value n = threshold n := by
  apply le_antisymm (value_le (good_threshold hn))
  by_cases ht : 2 ≤ threshold n
  · exact (fits_threshold n).lower ht
  have hpos := value_pos hn
  omega

theorem exact_criterion {n t : ℕ} (hn : 4 ≤ n) : t ≤ value n ↔ Fits n t := by
  rw [exact_value hn, fits_iff]

/-- Minimality formulation with no reference to an auxiliary search. -/
theorem first_forbidden {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {r | ∃ a b : ℕ, a < b ∧ a+b = r ∧ n < P a * P b} (value n) := by
  rw [exact_value hn]
  exact ⟨threshold_spec n, fun _ h => threshold_le h⟩

/-- The entire sequence, including both exceptional initial values. -/
theorem a400042 {n : ℕ} (hn : 2 ≤ n) :
    value n = if n ≤ 3 then 0 else threshold n := by
  split
  · exact value_initial hn (by omega)
  · exact exact_value (by omega)

end PrimeSupport
