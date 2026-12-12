/-
Finite estimates for the excess and the longest run of unit gaps in A403092.
All three quantities are compared to a common integer d = j+8.
-/
import HiccupStages

set_option autoImplicit false
namespace Hiccup

/-- k consecutive unit gaps wholly contained in the first n gaps,
counting the gap from a 1 to a 2 as the first. -/
def HasRun (n k : ℕ) : Prop :=
  ∃ i, 1 ≤ i ∧ i+k ≤ n+1 ∧ ∀ u < k, a (i+u+1) = a (i+u)+1

open Classical in
noncomputable def longest (n : ℕ) : ℕ := Nat.findGreatest (HasRun n) n

variable {x y d n k j r z : ℕ}

theorem longest_spec (n : ℕ) : HasRun n (longest n) := by
  classical
  apply Nat.findGreatest_spec (Nat.zero_le n)
  exact ⟨1,by decide,by omega,fun _ hu => by omega⟩

theorem HasRun.le (h : HasRun n k) : k ≤ longest n := by
  classical
  apply Nat.le_findGreatest _ h
  obtain ⟨i,_,_,_⟩ := h
  omega

theorem hit_successor {i : ℕ} (h : Hit (a i+1)) : a (i+1) = a i+1 := by
  obtain ⟨t,_,ht⟩ := h
  have hlt : i < t := strict.lt_iff_lt.mp (by omega)
  have := strict.monotone (show i+1 ≤ t by omega)
  have := inc i
  omega

theorem Span.run (s : Span x (k+2)) (hx : x+k+1 ≤ a (n+1)) :
    k ≤ longest n := by
  obtain ⟨i,hi,he⟩ := s.inside (x+1) (by omega) (by omega)
  have block (u : ℕ) (hu : u ≤ k) : a (i+u) = x+1+u := by
    induction u with
    | zero => exact he
    | succ u ih =>
      have prev := ih (by omega)
      rw [← Nat.add_assoc,hit_successor (s.inside _ (by omega) (by omega)),prev]
      omega
  apply HasRun.le
  refine ⟨i,hi,strict.le_iff_le.mp ?_,?_⟩
  · rw [block k le_rfl]
    omega
  · intro u hu
    rw [Nat.add_assoc,block _ (by omega),block _ (by omega)]
    omega

theorem Dense.run_le (h : Dense 1 y d) (hy : a (n+1) ≤ y+1) :
    longest n ≤ d := by
  obtain ⟨i,hi,hi',run⟩ := longest_spec n
  have block (u : ℕ) (hu : u ≤ longest n) : a (i+u) = a i+u := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [← Nat.add_assoc,run u (by omega),ih (by omega),Nat.add_assoc]
  have top := strict.monotone hi'
  rw [block _ le_rfl] at top
  by_contra bad
  have := above hi
  obtain ⟨q,hq,lo,up⟩ := h (a i) (by omega) (by omega)
  exact hq ⟨i+(q-a i),by omega,by rw [block _ (by omega)]; omega⟩

theorem extra_mono : Monotone fun i => a i - i := by
  apply monotone_nat_of_le_succ
  intro i
  have := inc i
  omega

theorem Round.excess (h : Round z r j) : a (z+2) - (z+2) = r+4+extent j := by
  rw [h.event.after]
  unfold nextZ
  omega

theorem Round.run_lower (h : Round z r j) (hn : z+2 ≤ n) : j+8 ≤ longest n + 9 := by
  by_cases hj : j < 2
  · omega
  have s := h.tail.large (by omega)
  have he : j+8 ≤ extent j := by
    obtain ⟨b,hb⟩ : ∃ b, j=b+2 := ⟨j-2,by omega⟩
    subst j
    rw [extent]
    omega
  have ha := strict.monotone (show z+2 ≤ n+1 by omega)
  rw [h.event.after] at ha
  unfold nextZ at ha
  rw [show j+8=j+6+2 by omega] at s
  have := s.run (n:=n) (by omega)
  omega

theorem nextJ_upper (r j : ℕ) : nextJ r j ≤ j+1 := by
  unfold nextJ
  split <;> omega

theorem Round.run_upper (h : Round z r j) (hn : n < nextZ z r j + 2) :
    longest n ≤ j+8+65 := by
  have h1 := strict.monotone (show n+1 ≤ nextZ z r j+2 by omega)
  rw [h.next.event.after] at h1
  have hb := h.next.next.covered.run_le h1
  apply le_trans hb
  have := nextJ_upper r j
  have := nextJ_upper (nextR r j) (nextJ r j)
  unfold cap
  split <;> omega

/-- A common scale for index, excess and longest run. -/
structure Estimates (n d : ℕ) : Prop where
  positive : 8 ≤ d
  index_lo : d^3 ≤ 12*n + 8*d^2
  index_hi : 12*n ≤ d^3 + 50*d^2
  diff_lo : d^2 ≤ 4*(a n - n) + 8*d
  diff_hi : 4*(a n - n) ≤ d^2 + 16*d
  run_lo : d ≤ longest n + 9
  run_hi : longest n ≤ d + 65

theorem Stage.estimates (h : Stage z r j) (lo : z+2 ≤ n) (hi : n < nextZ z r j+2) :
    Estimates n (j+8) := by
  have hr := h.small
  have he := extent_squares j
  refine ⟨by omega,?_,?_,?_,?_,h.run_lower lo,h.run_upper hi⟩
  · have := h.lowerZ
    omega
  · have hx := h.upperZ
    unfold nextZ at hi
    have hsq := Nat.pow_le_pow_left (show j+8+r ≤ 2*(j+8) by omega) 2
    nlinarith [he.1,Nat.zero_le j,Nat.zero_le (j^2)]
  · have he' : a (z+2) - (z+2) ≤ a n - n := extra_mono lo
    rw [h.excess] at he'
    nlinarith [he.2,Nat.zero_le j,Nat.zero_le r]
  · have he' : a n - n ≤ a (nextZ z r j+2) - (nextZ z r j+2) := extra_mono hi.le
    rw [h.next.excess] at he'
    have hr' := h.next.small
    have hj := nextJ_upper r j
    have hsq := Nat.pow_le_pow_left (show nextJ r j+9 ≤ j+10 by omega) 2
    nlinarith [(extent_squares (nextJ r j)).1,Nat.zero_le j]

theorem estimates (h : 71 ≤ n) : ∃ d, Estimates n d := by
  obtain ⟨z,r,j,s,l,u⟩ := locate h
  exact ⟨j+8,s.estimates l u⟩

end Hiccup
