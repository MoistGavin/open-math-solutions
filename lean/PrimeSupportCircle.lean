/-
The circular minimax problem A332877 and its proposed relation to
A332765. Open a cycle at the smallest prime and prepend the next
unused prime. Conversely, weave small and large indices and close
the resulting order into a cycle.
-/
import PrimeSupportLine
import PrimeSupportEndpoint

set_option autoImplicit false
namespace PrimeSupport
open Finset

def nextPos (m i : ℕ) := if i+1 < m then i+1 else 0

noncomputable def cycleCost (m : ℕ) (u : ℕ → ℕ) :=
  (range m).sup fun i => P (u i) * P (u (nextPos m i))

noncomputable def circle (m : ℕ) :=
  sInf {x : ℕ | ∃ u, Permutation m u ∧ cycleCost m u = x}

theorem cycle_edge {m i : ℕ} (u : ℕ → ℕ) (hi : i < m) :
    P (u i) * P (u (nextPos m i)) ≤ cycleCost m u :=
  le_sup (s := range m) (f := fun j => P (u j) * P (u (nextPos m j))) (mem_range.mpr hi)

/-- The order 0, m-1, 1, m-2, ... suggested by Ivan N. Ianakiev. -/
def weave (m i : ℕ) := if i%2 = 0 then i/2 else m-1-i/2

theorem weave_perm (m : ℕ) : Permutation m (weave m) := by
  apply mkPermutation
  · intro i hi
    unfold weave
    split <;> omega
  · intro i hi j hj he
    unfold weave at he
    split_ifs at he <;> omega

theorem weave_bound {m : ℕ} (hm : 2 ≤ m) : cycleCost m (weave m) ≤ onset (m+1) := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have him := mem_range.mp hi
  have hnext : nextPos m i < m := by unfold nextPos; split <;> omega
  have he : i ≠ nextPos m i := by unfold nextPos; split <;> omega
  have hs : weave m i + weave m (nextPos m i) < m+1 := by
    unfold nextPos
    split
    · unfold weave
      split_ifs <;> omega
    · have h := (weave_perm m).lt him
      rw [show weave m 0 = 0 by rfl]
      omega
  have hf := (onset_le (onset (m+1)) (m+1)).mp le_rfl
  rcases lt_trichotomy (weave m i) (weave m (nextPos m i)) with h | h | h
  · exact hf.product h hs
  · exact (he ((weave_perm m).inj hi (mem_range.mpr hnext) h)).elim
  · rw [Nat.mul_comm]
    exact hf.product h (by omega)

/-- Move a cut at position c to the start of the list. -/
def rotateIndex (m c i : ℕ) := if c+i < m then c+i else c+i-m

theorem rotate_lt {m c i : ℕ} (hc : c < m) (hi : i < m) : rotateIndex m c i < m := by
  unfold rotateIndex
  split <;> omega

theorem rotate_next {m c i : ℕ} (hc : c < m) (hi : i+1 < m) :
    rotateIndex m c (i+1) = nextPos m (rotateIndex m c i) := by
  unfold nextPos rotateIndex
  split_ifs <;> omega

def opened (m c : ℕ) (u : ℕ → ℕ) (i : ℕ) :=
  if i = 0 then m else u (rotateIndex m c (i-1))

theorem opened_perm {m c : ℕ} {u : ℕ → ℕ} (hu : Permutation m u) (hc : c < m) :
    Permutation (m+1) (opened m c u) := by
  apply mkPermutation
  · intro i hi
    unfold opened
    split
    · omega
    · exact (hu.lt (rotate_lt hc (by omega))).trans (Nat.lt_succ_self m)
  intro i hi j hj he
  have hir := rotate_lt hc (i := i-1) (by omega)
  have hjr := rotate_lt hc (i := j-1) (by omega)
  have hui := hu.lt hir
  have huj := hu.lt hjr
  unfold opened at he
  split_ifs at he
  · omega
  · omega
  · omega
  · have hr := hu.inj (mem_range.mpr hir) (mem_range.mpr hjr) he
    unfold rotateIndex at hr
    split_ifs at hr <;> omega

theorem opened_bound {m c : ℕ} {u : ℕ → ℕ} (hc : c < m) (hzero : u c = 0) :
    pathCost (m+1) (opened m c u) ≤ max (P m * P 0) (cycleCost m u) := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have him := mem_range.mp hi
  cases i with
  | zero =>
    have hrot : rotateIndex m c 0 = c := by simp [rotateIndex,hc]
    change P m * P (u (rotateIndex m c 0)) ≤ _
    rw [hrot,hzero]
    exact le_max_left _ _
  | succ j =>
    have hrot := rotate_lt hc (i := j) (by omega)
    apply le_trans _ (le_max_right _ _)
    change P (opened m c u (j+1)) * P (opened m c u (j+1+1)) ≤ cycleCost m u
    simp only [opened, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [rotate_next hc (by omega)]
    exact cycle_edge u hrot

theorem cycle_min {m : ℕ} {u : ℕ → ℕ} (hm : 5 ≤ m) (hu : Permutation m u) :
    onset (m+1) ≤ cycleCost m u := by
  obtain ⟨c,hc,hzero⟩ := hu.onto (a := 0) (by omega)
  have h := (path_min (opened_perm hu hc)).trans (opened_bound hc hzero)
  exact (le_max_iff.mp h).resolve_left (endpoint_lt hm).not_ge

theorem weave_optimal {m : ℕ} (hm : 5 ≤ m) :
    cycleCost m (weave m) = onset (m+1) :=
  le_antisymm (weave_bound (by omega)) (cycle_min hm (weave_perm m))

/-- The proposed identity between the two minimax sequences. -/
theorem a332877 {m : ℕ} (hm : 5 ≤ m) : circle m = line (m+1) := by
  rw [a332765]
  have h : IsLeast {x : ℕ | ∃ u, Permutation m u ∧ cycleCost m u = x} (onset (m+1)) := by
    refine ⟨⟨weave m,weave_perm m,weave_optimal hm⟩,?_⟩
    rintro x ⟨u,hu,rfl⟩
    exact cycle_min hm hu
  exact h.csInf_eq

theorem circle_inverse {n m : ℕ} (hn : 2 ≤ n) (hm : 5 ≤ m) :
    circle m ≤ n ↔ m+1 ≤ value n := by
  rw [a332877 hm,line_inverse hn (by omega)]

/-- The largest prime has two distinct neighbors when m≥3.
At least one of these has index at least one. -/
private theorem cycle_neighbor {m : ℕ} {u : ℕ → ℕ} (hm : 2 ≤ m) (hu : Permutation m u) :
    P (m-1) * P (if m = 2 then 0 else 1) ≤ cycleCost m u := by
  obtain ⟨c,hc,hmax⟩ := hu.onto (a := m-1) (by omega)
  have hnext : nextPos m c < m := by unfold nextPos; split <;> omega
  have hforward := cycle_edge u hc
  rw [hmax] at hforward
  by_cases h : (if m = 2 then 0 else 1) ≤ u (nextPos m c)
  · exact (Nat.mul_le_mul_left _ (monoP.monotone h)).trans hforward
  have h3 : 3 ≤ m := by split_ifs at h <;> omega
  let d := if c = 0 then m-1 else c-1
  have hd : d < m := by unfold d; split <;> omega
  have hdc : nextPos m d = c := by unfold nextPos d; split_ifs <;> omega
  have hne : d ≠ nextPos m c := by unfold d nextPos; split_ifs <;> omega
  have hune : u d ≠ u (nextPos m c) :=
    fun he => hne (hu.inj (mem_range.mpr hd) (mem_range.mpr hnext) he)
  have he := cycle_edge u hd
  rw [hdc,hmax,Nat.mul_comm] at he
  apply le_trans _ he
  apply Nat.mul_le_mul_left
  apply monoP.monotone
  split_ifs at * <;> omega

private theorem small_optimum {m : ℕ} (hm : 2 ≤ m) (hu : m ≤ 4) :
    cycleCost m (weave m) ≤ P (m-1) * P (if m = 2 then 0 else 1) := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have him := mem_range.mp hi
  interval_cases m <;> interval_cases i <;>
    norm_num [nextPos,weave,P0,P1,P2,P3]

theorem weave_all {m : ℕ} (hm : 2 ≤ m) : circle m = cycleCost m (weave m) := by
  by_cases h5 : 5 ≤ m
  · rw [a332877 h5,a332765,weave_optimal h5]
  have h : IsLeast {x : ℕ | ∃ u, Permutation m u ∧ cycleCost m u = x}
      (cycleCost m (weave m)) := by
    refine ⟨⟨weave m,weave_perm m,rfl⟩,?_⟩
    rintro x ⟨u,hu,rfl⟩
    exact (small_optimum hm (by omega)).trans (cycle_neighbor hm hu)
  exact h.csInf_eq

theorem circle_initial {m : ℕ} (hm : 2 ≤ m) (hu : m ≤ 4) :
    circle m = P (m-1) * P (if m = 2 then 0 else 1) := by
  rw [weave_all hm]
  exact le_antisymm (small_optimum hm hu) (cycle_neighbor hm (weave_perm m))

private theorem onset_initial {t : ℕ} (hl : 3 ≤ t) (hu : t ≤ 5) :
    onset t = if t = 3 then 10 else if t = 4 then 15 else 22 := by
  apply le_antisymm
  · rw [onset_le]
    intro a b hab hsum
    have ha : a ≤ 1 := by omega
    have hb : b ≤ 4 := by omega
    interval_cases t <;> interval_cases a <;> interval_cases b <;>
      first | omega | norm_num [P0,P1,P2,P3,P4]
  · interval_cases t
    · apply le_trans _ (onset_pair (a := 0) (b := 2) (by decide) rfl)
      rw [P0,P2]
      decide
    · apply le_trans _ (onset_pair (a := 1) (b := 2) (by decide) rfl)
      rw [P1,P2]
      decide
    · apply le_trans _ (onset_pair (a := 0) (b := 4) (by decide) rfl)
      rw [P0,P4]
      decide

/-- Exactly the two exceptional circle sizes 2 and 4 break the shift. -/
theorem circle_shift_iff {m : ℕ} (hm : 2 ≤ m) :
    circle m = line (m+1) ↔ m = 3 ∨ 5 ≤ m := by
  by_cases h5 : 5 ≤ m
  · exact iff_of_true (a332877 h5) (.inr h5)
  rw [circle_initial hm (by omega),a332765,onset_initial (by omega) (by omega)]
  interval_cases m <;> norm_num [P0,P1,P2,P3]

end PrimeSupport
