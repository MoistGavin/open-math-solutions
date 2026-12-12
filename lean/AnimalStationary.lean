/-
Up through any prescribed size, a sufficiently wide finite interval gives
the true half-plane counts. A path advances at most d units per step.
-/
import AnimalTranslate

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries
open scoped Classical

variable {d h : ℕ} {S : Row}

theorem stationary (odd : d%2=1) (fit : Fits d h S) (n N : ℕ)
    (wide : ∀ x ∈ positions d h S, x + d*n < N) :
    coeff n (Z d N * series d h S) = coeff n (signed d (range N) (positions d h S)) := by
  induction n using Nat.strong_induction_on generalizing h S with
  | h n ih =>
    by_cases hs : S.Nonempty
    · have size := card_pos.mpr hs
      have sub : positions d h S ⊆ range N := by
        intro x hx
        have := wide x hx
        exact mem_range.mpr (by omega)
      rw [series_step _ _ hs,signed_step sub (positions_free fit),card_positions fit,
        mul_left_comm (Z d N) (X^S.card),coeff_X_pow_mul',coeff_X_pow_mul']
      split
      · rename_i small
        rw [mul_sum,map_sum,← sum_children odd fit (signed d (range N)),map_sum]
        apply sum_congr rfl
        intro T ht
        have incl := mem_powerset.mp ht
        apply ih (n-S.card) (by omega) (fits_children incl)
        intro y hy
        have inrow : y ∈ positions d (h+1) (children d h S) := image_mono _ incl hy
        rw [positions_children odd fit] at inrow
        obtain ⟨x,hx,e⟩ := mem_nbr.mp inrow
        have := wide x hx
        have := e.2.2
        have len := Nat.mul_le_mul_left d (show n-S.card+1 ≤ n by omega)
        rw [Nat.mul_succ] at len
        omega
      · rfl
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [series_empty,positions,signed,Z]

theorem ratio (odd : d%2=1) (n N : ℕ) (wide : d*n ≤ N) :
    coeff n (Z d (N+1) * P d) = coeff n (U * Z d N) := by
  have fit : Fits d 0 {0} := by simp [Fits]
  have wall : positions d 0 {0} = {0} := by simp [positions,position]
  have room : ∀ x ∈ positions d 0 {0}, x + d*n < N+1 := by
    rw [wall]
    simpa using Nat.lt_succ_of_le wide
  rw [P_eq,mul_add,mul_one,map_add,stationary odd fit n (N+1) room,
    wall,← map_add,boundary]

end HalfAnimals
