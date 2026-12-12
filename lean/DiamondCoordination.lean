/-
Universal coordination formula. The full contribution of a stacking to
any shell is two products of counts of signs, one in each direction.
-/
import DiamondShells
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false
namespace DiamondNet
open Finset

theorem sum_growth (o : Point) (s : ℕ → Bool) (m : ℕ) :
    (∑ i ∈ range (m+2), #(slice o s (m+1) i)) =
      (∑ i ∈ range (m+1), #(slice o s m i)) + 5*m^2 + 13*m + 9 + cross s (m+1) := by
  have hs : (∑ i ∈ range (m+1), (#(slice o s (m+1) i) + 3*i)) =
      ∑ i ∈ range (m+1), (#(slice o s m i) + 6*(m+1)) := by
    exact sum_congr rfl fun i hi => gain o s (Nat.le_of_lt_succ (mem_range.mp hi))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul] at hs
  have ht := sum_range_id_mul_two (m+1)
  rw [Nat.add_sub_cancel] at ht
  have hb := boundary o s (m+1)
  rw [sum_range_succ]
  linarith

theorem north_growth (g : Stack) (m : ℕ) :
    northCount g (m+1) = northCount g m + 5*m^2 + 13*m + 9 + cross g.up (m+1) :=
  sum_growth _ _ _

theorem south_growth (g : Stack) (m : ℕ) :
    southCount g (m+1) = southCount g m + 5*m^2 + 7*m + 3 + cross g.dn (m+1) := by
  have h := sum_growth g.origin g.dn m
  rw [sum_range_succ' _ (m+1),sum_range_succ' (fun i => #(slice g.origin g.dn m i)) m] at h
  have hc := gain g.origin g.dn (m:=m) (d:=0) (by omega)
  unfold southCount
  linarith

@[simp] theorem cross_zero (s : ℕ → Bool) : cross s 0 = 0 := rfl

@[simp] theorem cross_one (s : ℕ → Bool) : cross s 1 = 0 := by
  cases e : s 0 <;> simp [cross,span,e,grow]

@[simp] theorem coord_zero (g : Stack) : coord g 0 = 1 := by
  rw [coord,first_sphere g _ (by omega)]
  simp [Reach]

@[simp] theorem coord_one (g : Stack) : coord g 1 = 4 := by
  have h0 : volume g (2*0) = 1 := by
    change volume g 0 = 1
    rw [volume,← first_sphere g 0 (by omega)]
    exact coord_zero g
  rw [volume_even] at h0
  change coord g (2*0+1) = 4
  rw [coord,first_sphere g _ (by omega),← volume,volume_odd,south_growth,cross_one]
  omega

theorem coord_even (g : Stack) {m : ℕ} (h : 0 < m) :
    coord g (2*m) = 10*m^2 + 2 + cross g.up m + cross g.dn m := by
  obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
  have e := shell_volume g (2*j)
  rw [show 2*j+2=2*(j+1) by omega,volume_even,volume_even,north_growth,south_growth] at e
  linarith

theorem coord_odd (g : Stack) (m : ℕ) :
    coord g (2*m+1) = 10*m^2 + 10*m + 4 + cross g.up m + cross g.dn (m+1) := by
  cases m with
  | zero => simp
  | succ j =>
    have e := shell_volume g (2*j+1)
    rw [show 2*j+1+2=2*(j+1)+1 by omega,volume_odd,volume_odd,
      north_growth,south_growth g (j+1)] at e
    linarith

/-- A direct evaluation using only the signs up to the two outer planes. -/
def formula (g : Stack) (n : ℕ) : ℕ :=
  let m := n/2
  if n = 0 then 1 else if n % 2 = 0 then
    10*m^2 + 2 + cross g.up m + cross g.dn m
  else
    10*m^2 + 10*m + 4 + cross g.up m + cross g.dn (m+1)

theorem coordination (g : Stack) (n : ℕ) : coord g n = formula g n := by
  by_cases hz : n = 0
  · simp [hz,formula]
  by_cases he : n % 2 = 0
  · simpa only [formula,if_neg hz,if_pos he, show 2 * (n/2) = n by omega] using
      coord_even g (m:=n/2) (by omega)
  · simpa only [formula,if_neg hz,if_neg he, show 2 * (n/2)+1 = n by omega] using
      coord_odd g (n/2)

end DiamondNet
