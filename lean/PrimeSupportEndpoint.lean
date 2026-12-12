/-
For m≥5 the edge from 2 to P m costs strictly less than the optimum
for the first m+1 primes. This strict inequality is the arithmetic
input in the comparison between the linear and circular problems.
-/
import PrimeSupportOnsets

set_option autoImplicit false
namespace PrimeSupport

private theorem short_pi {p d : ℕ} (hp : p < (d+1)*(d+1)) :
    p.sqrt.primeCounting ≤ d.primeCounting := by
  apply Nat.monotone_primeCounting
  by_contra! h
  exact hp.not_ge ((Nat.mul_le_mul h h).trans (Nat.sqrt_le p))

private theorem index_dominates {m : ℕ} (hm : 7 ≤ m) :
    2 * (2*P m).sqrt.primeCounting < m := by
  by_cases h25 : P m < 25
  · have h := short_pi (p := 2*P m) (d := 6) (by omega)
    rw [show Nat.primeCounting 6 = 3 by decide] at h
    omega
  have h9 : 9 ≤ m := by
    have h : ¬ P m ≤ 24 := by omega
    rw [P_le_iff,show Nat.primeCounting 24 = 9 by decide] at h
    omega
  by_cases h61 : P m < 61
  · have h := short_pi (p := 2*P m) (d := 10) (by omega)
    rw [show Nat.primeCounting 10 = 4 by decide] at h
    omega
  have h17 : 17 ≤ m := by
    have h : ¬ P m ≤ 60 := by omega
    rw [P_le_iff,show Nat.primeCounting 60 = 17 by decide] at h
    omega
  by_cases h73 : P m < 73
  · have h := short_pi (p := 2*P m) (d := 12) (by omega)
    rw [show Nat.primeCounting 12 = 5 by decide] at h
    omega
  have h20 : 20 ≤ m := by
    have h : ¬ P m ≤ 72 := by omega
    rw [P_le_iff,show Nat.primeCounting 72 = 20 by decide] at h
    omega
  by_cases h361 : P m < 361
  · have h := short_pi (p := 2*P m) (d := 26) (by omega)
    rw [show Nat.primeCounting 26 = 9 by decide] at h
    omega
  let s := (P m).sqrt
  have hs : 19 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hp : (P m).primeCounting ≤ m+1 := by
    have hn : ¬ P (m+1) ≤ P m := (monoP (Nat.lt_succ_self m)).not_ge
    rw [P_le_iff] at hn
    omega
  have hden := square_density hs
  have hcnt : (s*s).primeCounting ≤ m+1 :=
    (Nat.monotone_primeCounting (Nat.sqrt_le _)).trans hp
  have hlt : 2*P m < (2*s+1+1)*(2*s+1+1) := by
    have hroot : P m < (s+1)*(s+1) := Nat.lt_succ_sqrt _
    nlinarith
  have hsmall := short_pi hlt
  have hlin := pi_linear (s := 2*s+1) (by omega)
  omega

theorem endpoint_lt {m : ℕ} (hm : 5 ≤ m) : P m * P 0 < onset (m+1) := by
  rw [P0]
  by_cases h7 : m < 7
  · rcases (show m = 5 ∨ m = 6 by omega) with rfl | rfl
    · apply lt_of_lt_of_le _ (onset_pair (a := 2) (b := 3) (by decide) rfl)
      rw [P2,P3,P5]
      decide
    · apply lt_of_lt_of_le _ (onset_pair (a := 2) (b := 4) (by decide) rfl)
      rw [P2,P4,P6]
      decide
  have hbig := index_dominates (m := m) (by omega)
  by_contra! h
  rw [Nat.mul_comm,onset_le] at h
  have := h.sqrt_bound
  omega

end PrimeSupport
