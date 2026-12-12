/-
Mathar's question at A400042. Classify every equality under the
alignment seen in the tables, and rule out every eventual translation.
-/
import PrimeSupportExact
import PrimeSupportBoundary

set_option autoImplicit false
namespace PrimeSupport
open Partition

private theorem compare_early {n : ℕ} (hn : 3 ≤ n) (hu : n ≤ 60) :
    value n ≤ largest (n-3) ∧
    (value n = largest (n-3) ↔ n ≤ 29 ∨ 35 ≤ n ∧ n ≤ 39) := by
  by_cases h3 : n = 3
  · subst n
    rw [value_initial (by decide) (by decide), largest_formula]
    decide
  have h4 : 4 ≤ n := by omega
  rw [exact_value h4,threshold_small h4 hu]
  have heq (a b : ℕ) : a = b ↔ a ≤ b ∧ ¬a+1 ≤ b := by omega
  rw [heq (step n) (largest _), le_largest, le_largest]
  unfold step
  split_ifs <;> omega

theorem sqrt_upper {n : ℕ} (hn : 4 ≤ n) :
    value n ≤ 2*n.sqrt.primeCounting+1 := by
  rw [exact_value hn]
  exact (fits_threshold n).sqrt_bound

private theorem compare_late {n : ℕ} (hn : 61 ≤ n) :
    value n < largest (n-3) := by
  have h4 : 4 ≤ n := by omega
  have hs := Nat.sqrt_le n
  have hu := sqrt_upper h4
  rw [← Nat.add_one_le_iff, le_largest]
  have helper (k : ℕ) (h : value n + 1 ≤ k) (hk : 3*k*k ≤ 4*(n-3)) :
      3 * (value n+1) * (value n+1) ≤ 4*(n-3) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ h) h).trans hk
  by_cases h77 : n < 77
  · have ht : threshold n ≤ 7 :=
      threshold_le ⟨3,4,by decide,rfl,by rw [P3,P4]; omega⟩
    rw [← exact_value h4] at ht
    exact helper 8 (by omega) (by omega)
  by_cases h91 : n < 91
  · have ht : threshold n ≤ 8 :=
      threshold_le ⟨3,5,by decide,rfl,by rw [P3,P5]; omega⟩
    rw [← exact_value h4] at ht
    exact helper 9 (by omega) (by omega)
  by_cases h10 : n.sqrt ≤ 10
  · have hpi := Nat.monotone_primeCounting h10
    rw [show Nat.primeCounting 10 = 4 by decide] at hpi
    exact helper 10 (by omega) (by omega)
  by_cases h12 : n.sqrt ≤ 12
  · have hpi := Nat.monotone_primeCounting h12
    rw [show Nat.primeCounting 12 = 5 by decide] at hpi
    have h11 : 11 ≤ n.sqrt := by omega
    have h121 := (Nat.mul_le_mul h11 h11).trans hs
    exact helper 12 (by omega) (by omega)
  by_cases h16 : n.sqrt ≤ 16
  · have hpi := Nat.monotone_primeCounting h16
    rw [show Nat.primeCounting 16 = 6 by decide] at hpi
    have h13 : 13 ≤ n.sqrt := by omega
    have h169 := (Nat.mul_le_mul h13 h13).trans hs
    exact helper 14 (by omega) (by omega)
  have hlin := pi_linear (s := n.sqrt) (by omega)
  have hv : 3 * (value n + 1) ≤ 2 * n.sqrt + 24 := by omega
  have hsq := Nat.mul_le_mul hv hv
  have h17 : 17 ≤ n.sqrt := by omega
  have hdiff : n-3+3 = n := by omega
  nlinarith [Nat.mul_le_mul h17 (le_refl n.sqrt)]

/-- All coincidences under the table alignment, and the sign everywhere. -/
theorem comparison {n : ℕ} (hn : 3 ≤ n) :
    value n ≤ largest (n-3) ∧
    (value n = largest (n-3) ↔ n ≤ 29 ∨ 35 ≤ n ∧ n ≤ 39) := by
  by_cases h : n ≤ 60
  · exact compare_early hn h
  have hl := compare_late (n := n) (by omega)
  omega

theorem first_mismatch :
    IsLeast {n : ℕ | 3 ≤ n ∧ value n ≠ largest (n-3)} 30 ∧
    value 30 = 5 ∧ largest 27 = 6 := by
  have h30 : value 30 = 5 := by
    rw [exact_value (by decide),threshold_small (by decide) (by decide)]
    rfl
  have h27 : largest 27 = 6 := by
    have hl := (le_largest 27 6).mpr (by decide)
    have hu := mt (le_largest 27 7).mp (by decide)
    omega
  refine ⟨⟨⟨by decide,by rw [h30,show 30-3=27 by decide,h27]; decide⟩,?_⟩,h30,h27⟩
  intro n hn
  exact le_of_not_gt fun hlt => hn.2 ((comparison hn.1).2.mpr (.inl (by omega)))

/-- No relative offset gives identical tails. -/
theorem all_offsets (i j : ℕ) : ∃ N : ℕ, ∀ n ≥ N, value (n+i) < largest (n+j) := by
  refine ⟨(24+i)*(24+i),?_⟩
  intro n hn
  let s := (n+i).sqrt
  have hroot : 24+i ≤ s := Nat.le_sqrt.mpr (le_trans hn (Nat.le_add_right _ _))
  have hsmall : 24 ≤ s := by omega
  have hsq : s*s ≤ n+i := Nat.sqrt_le _
  have hmin := Nat.mul_le_mul hsmall hsmall
  have hlin := pi_linear (s := s) (by omega)
  have hup : value (n+i) ≤ 2*s.primeCounting+1 := sqrt_upper (by omega)
  have hv : value (n+i)+1 ≤ s := by omega
  have hgap := Nat.mul_le_mul (show 4 ≤ s by omega) (show i ≤ s by omega)
  have hs : s ≤ largest (n+j) := by
    rw [le_largest, Nat.mul_assoc]
    omega
  exact Nat.lt_of_succ_le (hv.trans hs)

end PrimeSupport
