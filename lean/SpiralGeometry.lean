/-
The Eisenstein hexagonal spiral in OEIS A401675.
The pair (a,b) stands for a+b(1+ω) as in the source program.
The first point of ring r is (r,1-r), and each side has r points.
-/
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Find
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace EisensteinSpiral

abbrev Point := ℤ × ℤ

def last (r : ℕ) := 3*r*(r+1)

theorem last_succ (r : ℕ) : last (r+1) = last r + 6*(r+1) := by
  unfold last
  ring

theorem last_strict : StrictMono last := strictMono_nat_of_lt_succ fun r => by
  rw [last_succ]
  omega

theorem last_above (n : ℕ) : ∃ r, n ≤ last r := by
  exact ⟨n,by unfold last; nlinarith⟩

def level (n : ℕ) := Nat.find (last_above n)

theorem level_last (n : ℕ) : n ≤ last (level n) := Nat.find_spec (last_above n)

theorem level_le_iff (n r : ℕ) : level n ≤ r ↔ n ≤ last r := by
  constructor
  · exact fun h => le_trans (level_last n) (last_strict.monotone h)
  · exact fun h => Nat.find_min' (last_above n) h

theorem level_mono : Monotone level :=
  fun _ j h => (level_le_iff _ _).mpr (h.trans (level_last j))

@[simp] theorem level_zero : level 0 = 0 := Nat.eq_zero_of_le_zero
  ((level_le_iff 0 0).mpr (by decide))

theorem level_pos {n : ℕ} (hn : 0 < n) : 0 < level n := by
  have h := level_last n
  by_contra! e
  rw [Nat.eq_zero_of_le_zero e] at h
  exact hn.not_ge h

theorem level_block (r j : ℕ) (hj : j < 6*(r+1)) : level (last r + 1 + j) = r+1 := by
  have e := level_le_iff (last r + 1 + j) r
  have f := level_le_iff (last r + 1 + j) (r+1)
  rw [last_succ] at f
  omega

/-- Index within the ring, from 1 to 6r. The center has index zero. -/
def slot (n : ℕ) := n - last (level n - 1)

theorem slot_block (r j : ℕ) (hj : j < 6*(r+1)) : slot (last r + 1 + j) = j+1 := by
  rw [slot,level_block _ _ hj,Nat.add_sub_cancel]
  omega

theorem blocks {n : ℕ} (hn : 0 < n) : ∃ r j, n = last r + 1 + j ∧ j < 6*(r+1) := by
  obtain ⟨r,e⟩ : ∃ r, level n = r+1 := ⟨level n-1,by have := level_pos hn; omega⟩
  have a := level_le_iff n r
  have b := level_last n
  rw [e,last_succ] at b
  exact ⟨r,n-(last r+1),by omega,by omega⟩

theorem slot_pos {n : ℕ} (hn : 0 < n) : 1 ≤ slot n := by
  obtain ⟨r,j,rfl,hj⟩ := blocks hn
  rw [slot_block _ _ hj]
  omega

theorem slot_bound (n : ℕ) : slot n ≤ 6 * level n := by
  by_cases h : n = 0
  · simp [h,slot]
  obtain ⟨r,j,rfl,hj⟩ := blocks (Nat.pos_of_ne_zero h)
  rw [slot_block _ _ hj,level_block _ _ hj]
  omega

/-- Six half-open sides, in the order of the OEIS enumeration. -/
def edge (r t : ℕ) : Point :=
  if t ≤ r then (r,(t:ℤ)-r)
  else if t ≤ 2*r then (2*(r:ℤ)-t,(t:ℤ)-r)
  else if t ≤ 3*r then (2*(r:ℤ)-t,r)
  else if t ≤ 4*r then (-(r:ℤ),4*(r:ℤ)-t)
  else if t ≤ 5*r then ((t:ℤ)-5*r,4*(r:ℤ)-t)
  else ((t:ℤ)-5*r,-(r:ℤ))

def point (n : ℕ) : Point := edge (level n) (slot n)

@[simp] theorem point_zero : point 0 = (0,0) := by simp [point,slot,edge,last]

theorem point_block (r j : ℕ) (hj : j < 6*(r+1)) :
    point (last r + 1 + j) = edge (r+1) (j+1) := by
  rw [point,level_block _ _ hj,slot_block _ _ hj]

def radius (z : Point) := max z.1.natAbs (max z.2.natAbs (z.1+z.2).natAbs)

theorem radius_edge (r t : ℕ) (ht : t ≤ 6*r) : radius (edge r t) = r := by
  unfold edge
  split_ifs <;> simp only [radius] <;> omega

theorem radius_point (n : ℕ) : radius (point n) = level n :=
  radius_edge _ _ (slot_bound n)

theorem edge_inj {r t u : ℕ} (ht : 0 < t) (_ht' : t ≤ 6*r) (hu : 0 < u) (hu' : u ≤ 6*r)
    (e : edge r t = edge r u) : t = u := by
  unfold edge at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> omega

theorem point_inj : Function.Injective point := by
  intro i j h
  have e : level i = level j := by rw [← radius_point,← radius_point,h]
  have f : slot i = slot j := by
    by_cases hi : i = 0
    · have k := level_last j
      rw [← e,hi,level_zero] at k
      rw [hi,Nat.eq_zero_of_le_zero k]
    by_cases hj : j = 0
    · have k := level_last i
      rw [e,hj,level_zero] at k
      rw [hj,Nat.eq_zero_of_le_zero k]
    unfold point at h
    rw [e] at h
    exact edge_inj (slot_pos (by omega)) (e ▸ slot_bound i) (slot_pos (by omega))
      (slot_bound j) h
  have l (n : ℕ) : last (level n-1) ≤ n := by
    by_cases h₀ : n = 0
    · simp [h₀,last]
    obtain ⟨r,k,rfl,hk⟩ := blocks (Nat.pos_of_ne_zero h₀)
    rw [level_block _ _ hk,Nat.add_sub_cancel]
    omega
  have li := l i
  have lj := l j
  unfold slot at f
  rw [e] at li f
  omega

def gap (p q : Point) : ℕ := Int.gcd (p.1-q.1) (p.2-q.2)

/-- The number of earlier visible points, using the source gcd criterion. -/
def count (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun m => gap (point n) (point m) = 1).card

theorem gap_pos {m n : ℕ} (hm : m < n) : 0 < gap (point n) (point m) := by
  have h : point n ≠ point m := point_inj.ne hm.ne'
  rw [Nat.pos_iff_ne_zero, gap, ne_eq, Int.gcd_eq_zero_iff, sub_eq_zero, sub_eq_zero]
  exact fun e => h (Prod.ext e.1 e.2)

theorem gap_bound {m n : ℕ} (hm : m < n) :
    gap (point n) (point m) ≤ 2 * level n := by
  have a := radius_point n
  have b := radius_point m
  have c := level_mono hm.le
  unfold radius at a b
  by_cases h : (point n).1 = (point m).1
  · simp only [gap,Int.gcd,h,sub_self,Int.natAbs_zero,Nat.gcd_zero_left]
    omega
  · apply le_trans (Nat.gcd_le_left _ (by omega))
    omega

end EisensteinSpiral
