/-
Index a point by the two linear forms belonging to a side. As we go
round a ring the forms are consecutive entries of the cyclic list
x, x+y, y, -x, -x-y, -y. They recover the radius and position on
that side, and preserve coordinate-wise congruence for every modulus.
-/
import SpiralGeometry
import SpiralResidues
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
namespace EisensteinSpiral
open Finset

def face (p : Point) : ℕ → Point
  | 0 => (p.1,p.1+p.2)
  | k+1 => let q := face p k; (q.2,q.2-q.1)

def Cong (d : ℕ) (p q : Point) :=
  p.1 ≡ q.1 [ZMOD d] ∧ p.2 ≡ q.2 [ZMOD d]

theorem gap_face (p q : Point) (d k : ℕ) :
    d ∣ gap p q ↔ Cong d (face q k) (face p k) := by
  induction k with
  | zero =>
    simp only [gap,Int.dvd_gcd_iff,← Int.modEq_iff_dvd,face,Cong]
    exact ⟨fun h => ⟨h.1,h.1.add h.2⟩,fun h => ⟨h.1,h.1.add_left_cancel h.2⟩⟩
  | succ k ih =>
    rw [ih]
    simp only [face,Cong]
    constructor
    · exact fun h => ⟨h.2,h.2.sub h.1⟩
    · rintro ⟨h,e⟩
      have f := h.sub e
      rw [sub_sub_cancel,sub_sub_cancel] at f
      exact ⟨f,h⟩

theorem face_edge (r j k : ℕ) (hk : k < 6)
    (lo : k*r ≤ j) (hi : j < (k+1)*r) :
    face (edge r (j+1)) k = (↑r,↑(j-k*r+1)) := by
  interval_cases k <;> norm_num at lo hi ⊢
  all_goals
    unfold edge
    split_ifs <;> first | omega | (simp only [face,Prod.mk.injEq,true_and]; omega)

def arc (p : Point) (d r j k : ℕ) :=
  strip d (face p k).1 (face p k).2 r (min r (j-k*r))

def sector (p : Point) (d R k : ℕ) :=
  triangle d (face p k).1 (face p k).2 R

def mark (d : ℕ) (p q : Point) : ℕ := if d ∣ gap p q then 1 else 0

/-- Contribution from the first j points on ring r. -/
def partialRing (p : Point) (d r j : ℕ) := ∑ k ∈ range 6, arc p d r j k

/-- Contribution from the center and all rings through R. -/
def disk (p : Point) (d R : ℕ) :=
  mark d p (0,0) + ∑ k ∈ range 6, sector p d R k

variable {d : ℕ} (hd : 0 < d)

include hd

theorem arc_succ {p : Point} {r j k : ℕ} (hr : 0 < r) (hk : k < 6) :
    arc p d r (j+1) k = arc p d r j k +
      if k = j/r then mark d p (edge r (j+1)) else 0 := by
  unfold arc
  by_cases e : k = j/r
  · have lo : k*r ≤ j := by rw [e]; exact Nat.div_mul_le_self _ _
    have hi : j < (k+1)*r := (Nat.div_lt_iff_lt_mul hr).mp (by omega)
    have hu := hi
    rw [add_mul,one_mul] at hu
    rw [if_pos e,min_eq_right (show j+1-k*r ≤ r by omega),
      min_eq_right (show j-k*r ≤ r by omega),show j+1-k*r = j-k*r+1 by omega,strip_succ hd]
    unfold mark
    apply congrArg (fun t : ℕ => strip d (face p k).1 (face p k).2 r (j-k*r) + t)
    apply if_congr _ rfl rfl
    rw [gap_face p _ d k,face_edge r j k hk lo hi]
    rfl
  · have h : min r (j+1-k*r) = min r (j-k*r) := by
      by_cases hl : k*r ≤ j
      · have ho : (k+1)*r ≤ j := le_of_not_gt fun h =>
          e (Nat.div_eq_of_lt_le hl h).symm
        rw [add_mul,one_mul] at ho
        omega
      · omega
    rw [if_neg e,h,add_zero]

theorem prefix_zero (p : Point) (r : ℕ) : partialRing p d r 0 = 0 := by
  simp [partialRing,arc,strip_zero hd]

theorem prefix_succ (p : Point) (r j : ℕ) (hj : j < 6*r) :
    partialRing p d r (j+1) = partialRing p d r j + mark d p (edge r (j+1)) := by
  have hr : 0 < r := by omega
  have hjr := (Nat.div_lt_iff_lt_mul hr).mpr hj
  unfold partialRing
  rw [sum_congr (s₂:=range 6) (g:=fun k => arc p d r j k +
    if k = j/r then mark d p (edge r (j+1)) else 0)
    rfl (fun _ hk => arc_succ hd hr (mem_range.mp hk)),sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem (j/r) (mem_range.mpr hjr) (fun k _ h => if_neg h),if_pos rfl]

theorem disk_zero (p : Point) : disk p d 0 = mark d p (0,0) := by
  simp [disk,sector,triangle_zero hd]

theorem disk_succ (p : Point) (r : ℕ) :
    disk p d (r+1) = disk p d r + partialRing p d (r+1) (6*(r+1)) := by
  have hs (k : ℕ) (hk : k ∈ range 6) :
      sector p d (r+1) k = sector p d r k + arc p d (r+1) (6*(r+1)) k := by
    have hi : (k+1)*(r+1) ≤ 6*(r+1) := Nat.mul_le_mul_right _ (mem_range.mp hk)
    rw [add_mul,one_mul] at hi
    simp only [sector,triangle_succ hd,arc,min_eq_left (show r+1 ≤ 6*(r+1)-k*(r+1) by omega)]
  unfold disk partialRing
  rw [sum_congr rfl hs,sum_add_distrib,add_assoc]

end EisensteinSpiral
