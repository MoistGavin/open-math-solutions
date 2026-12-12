/-
Two explicit forms of the answer. At level t the first admissible n
is the largest squarefree semiprime with zero-based index sum t-1.
For a single n a search through the first π(√n)+1 left indices suffices.
-/
import PrimeSupportExact
import Mathlib.Data.Finset.Max

set_option autoImplicit false
namespace PrimeSupport
open Finset

noncomputable def onset (t : ℕ) : ℕ :=
  (range (t/2)).sup fun i => P i * P (t-1-i)

theorem onset_le (n t : ℕ) : onset t ≤ n ↔ Fits n t := by
  unfold onset
  rw [Finset.sup_le_iff]
  constructor
  · intro h a b hab hsum
    have he : t-1-a = b := by omega
    simpa only [he] using h a (mem_range.mpr (by omega))
  · intro h i hi
    have := mem_range.mp hi
    exact h _ _ (by omega) (by omega)

theorem onset_pair {t a b : ℕ} (hab : a < b) (hsum : a+b+1 = t) :
    P a * P b ≤ onset t :=
  (onset_le _ _).mp le_rfl _ _ hab hsum

theorem onset_pos {t : ℕ} (ht : 2 ≤ t) : 6 ≤ onset t := by
  have h := onset_pair (t := t) (a := 0) (b := t-1) (by omega) (by omega)
  have h1 := monoP.monotone (show 1 ≤ t-1 by omega)
  rw [P0] at h
  rw [P1] at h1
  omega

theorem onset_strict {t : ℕ} (ht : 2 ≤ t) : onset t < onset (t+1) := by
  have hs : (range (t/2)).Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup _ hs (fun j => P j * P (t-1-j))
  have hlt := mem_range.mp hi
  change onset t = P i * P (t-1-i) at he
  rw [he]
  exact (Nat.mul_lt_mul_of_pos_left (monoP (show t-1-i < t-i by omega))
    (primeP i).pos).trans_le (onset_pair (by omega) (by omega))

theorem onset_iff {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    onset t ≤ n ↔ t ≤ value n := by
  by_cases h4 : 4 ≤ n
  · rw [exact_criterion h4, onset_le]
  rw [value_initial hn (by omega)]
  have := onset_pos ht
  omega

theorem first_level {t : ℕ} (ht : 2 ≤ t) :
    IsLeast {n : ℕ | 2 ≤ n ∧ t ≤ value n} (onset t) := by
  have hn : 2 ≤ onset t := le_trans (by decide : 2 ≤ 6) (onset_pos ht)
  exact ⟨⟨hn,(onset_iff hn ht).mp le_rfl⟩,fun _ h => (onset_iff h.1 ht).mpr h.2⟩

theorem level_iff {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    value n = t ↔ onset t ≤ n ∧ n < onset (t+1) := by
  rw [onset_iff hn ht, ← not_le (a := onset (t+1)), onset_iff hn (by omega)]
  omega

/-- Smallest forbidden partner for a fixed index i. -/
noncomputable def partner (n i : ℕ) : ℕ :=
  max (i+1) (n / P i).primeCounting

theorem partner_le (n i j : ℕ) :
    partner n i ≤ j ↔ i < j ∧ n < P i * P j := by
  have hp : (n / P i).primeCounting ≤ j ↔ n / P i < P j := by
    rw [← not_lt (a := j), ← P_le_iff]
    omega
  unfold partner
  rw [max_le_iff,hp,Nat.div_lt_iff_lt_mul (primeP i).pos,Nat.mul_comm (P j)]
  rfl

noncomputable def candidates (n : ℕ) : Finset ℕ :=
  (range (n.sqrt.primeCounting + 1)).image (fun i => i + partner n i)

theorem candidates_nonempty (n : ℕ) : (candidates n).Nonempty :=
  ⟨_,mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),rfl⟩⟩

theorem prime_count_formula {n : ℕ} (hn : 4 ≤ n) :
    value n = (candidates n).min' (candidates_nonempty n) := by
  rw [exact_value hn]
  apply le_antisymm
  · apply Finset.le_min'
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨hlt,hprod⟩ := (partner_le n i (partner n i)).mp le_rfl
    exact threshold_le ⟨i,_,hlt,rfl,hprod⟩
  · obtain ⟨i,j,hlt,he,hprod⟩ := threshold_spec n
    have hbound := (fits_threshold n).sqrt_bound
    have hi : i ∈ range (n.sqrt.primeCounting+1) := mem_range.mpr (by omega)
    have hmem : i+partner n i ∈ candidates n := mem_image.mpr ⟨i,hi,rfl⟩
    have hmin := Finset.min'_le (candidates n) _ hmem
    have hp := (partner_le n i j).mpr ⟨hlt,hprod⟩
    omega

end PrimeSupport
