/-
Reading a block of omitted integers in A403092. Most spacings are copied
with an extra unit. A spacing of five suppresses one output gap.
-/
import HiccupSequence

set_option autoImplicit false
namespace Hiccup

/-- Two consecutive missing integers at distance d, with every interior
integer present. -/
structure Span (x d : ℕ) : Prop where
  first : Hole x
  last : Hole (x+d)
  inside : ∀ k, x < k → k < x+d → Hit k

/-- At input index t, the sequence has just jumped over y. -/
structure Event (t y : ℕ) : Prop where
  hole : Hole y
  after : a t = y+1

/-- At the start of a block, two preceding integers are present.
If the input begins immediately, the third must also be present. -/
structure Anchor (x t : ℕ) : Prop where
  lower : 5 ≤ x
  near : Hit (x-1)
  far : Hit (x-2)
  start : t=x+2 ∨ (t=x ∧ Hit (x-3))

variable {x y d t m k : ℕ}

theorem Anchor.range (anc : Anchor x t) : x ≤ t ∧ t ≤ x+2 := by
  rcases anc.start with h|⟨h,_⟩ <;> omega

theorem Span.anchor (s : Span x d) (hx : 5 ≤ x) (hd : 4 ≤ d) :
    Anchor (x+d) (x+d) := by
  refine ⟨by omega, s.inside _ (by omega) (by omega), s.inside _ (by omega) (by omega),
    .inr ⟨rfl,s.inside _ (by omega) (by omega)⟩⟩

theorem both (hk : 2 ≤ k) (h : Hit k) (p : Hit (k-2)) : a k = a (k-1)+1 := by
  rcases step hk with h' | ⟨_,⟨_,d'⟩|⟨_,d'⟩⟩
  · exact h'.1
  · exact (d' h).elim
  · exact (d' p).elim

theorem near_only (hk : 2 ≤ k) (h : Hit k) (p : Hit (k-5)) : a k = a (k-1)+1 := by
  rcases step hk with h' | ⟨_,⟨_,d'⟩|⟨d',_⟩⟩
  · exact h'.1
  · exact (d' h).elim
  · exact (d' p).elim

theorem far_only (hk : 2 ≤ k) (h : Hit (k-2)) (p : Hole (k-5)) : a k = a (k-1)+1 := by
  rcases step hk with h' | ⟨_,⟨d',_⟩|⟨_,d'⟩⟩
  · exact h'.1
  · exact (p d').elim
  · exact (d' h).elim

theorem jump_near (hk : 2 ≤ k) (h : Hole k) (p : Hit (k-5)) : a k = a (k-1)+2 := by
  rcases step hk with ⟨_,⟨_,d'⟩|⟨d',_⟩⟩ | h'
  · exact (h d').elim
  · exact (d' p).elim
  · exact h'.1

theorem jump_far (hk : 2 ≤ k) (h : Hole (k-2)) (p : Hole (k-5)) : a k = a (k-1)+2 := by
  rcases step hk with ⟨_,⟨d',_⟩|⟨_,d'⟩⟩ | h'
  · exact (p d').elim
  · exact (h d').elim
  · exact h'.1

theorem omitted (hm : 1 ≤ m) (h : a m = a (m-1)+2) : Hole (a (m-1)+1) := by
  rintro ⟨i,_,hi⟩
  by_cases e : i < m
  · have := strict.monotone (show i ≤ m-1 by omega)
    omega
  · have := strict.monotone (show m ≤ i by omega)
    omega

/-- Reading m-t input positions ending in one jump yields a spacing m-t+1. -/
theorem emit (e : Event t y) (ht : t<m)
    (hg : ∀ j, t<j → j<m → a j = a (j-1)+1) (hm : a m = a (m-1)+2) :
    Span y (m-t+1) ∧ Event m (y+(m-t+1)) := by
  have inside (j : ℕ) (hj : t ≤ j) (hj' : j<m) : a j = y+1+(j-t) := by
    induction j, hj using Nat.le_induction with
    | base => simpa using e.after
    | succ j hj ih =>
      have h := hg (j+1) (by omega) hj'
      rw [Nat.add_sub_cancel] at h
      have := ih (by omega)
      omega
  have h := inside (m-1) (by omega) (by omega)
  have last := omitted (by omega) hm
  rw [show a (m-1)+1 = y+(m-t+1) by omega] at last
  refine ⟨⟨e.hole,last,?_⟩,⟨last,by omega⟩⟩
  intro j hj hj'
  have ht0 : 1 ≤ t := by
    by_contra bad
    have he := e.after
    rw [show t=0 by omega,show a 0=0 by rfl] at he
    omega
  refine ⟨t+(j-y-1),by omega,?_⟩
  rw [inside _ (by omega) (by omega)]
  omega

theorem Span.units (s : Span x d) (anc : Anchor x t)
    (h : t<k) (h' : k<x+d) : a k = a (k-1)+1 := by
  have := anc.lower
  have := anc.range
  have hit := s.inside k (by omega) h'
  by_cases h2 : k = x+2
  · apply near_only (by omega) hit
    rcases anc.start with h3|⟨_,h3⟩
    · omega
    · rw [show k-5 = x-3 by omega]
      exact h3
  · apply both (by omega) hit
    by_cases h1 : k = x+1
    · rw [show k-2 = x-1 by omega]
      exact anc.near
    · exact s.inside _ (by omega) (by omega)

theorem Span.jump (s : Span x d) (anc : Anchor x t)
    (hd : 3 ≤ d) (h5 : d ≠ 5) : a (x+d) = a (x+d-1)+2 := by
  have := anc.lower
  apply jump_near (by omega) s.last
  by_cases h3 : d=3
  · rw [show x+d-5=x-2 by omega]
    exact anc.far
  by_cases h4 : d=4
  · rw [show x+d-5=x-1 by omega]
    exact anc.near
  exact s.inside _ (by omega) (by omega)

theorem Span.copy (s : Span x d) (anc : Anchor x t) (e : Event t y)
    (hd : 3 ≤ d) (h5 : d ≠ 5) :
    Span y (x+d-t+1) ∧ Event (x+d) (y+(x+d-t+1)) := by
  have := anc.range
  exact emit e (by omega) (fun _ => s.units anc) (s.jump anc hd h5)

theorem Span.join (s : Span x 5) (r : Span (x+5) d) (anc : Anchor x t) (e : Event t y)
    (hd : 3 ≤ d) (h5 : d ≠ 5) :
    Span y (x+5+d-t+1) ∧ Event (x+5+d) (y+(x+5+d-t+1)) := by
  have := anc.range
  have ax := s.anchor anc.lower (by decide)
  refine emit e (by omega) ?_ (r.jump ax hd h5)
  intro j hj hj'
  by_cases h : j = x+5
  · apply far_only (by omega) (s.inside _ (by omega) (by omega))
    rw [show j-5=x by omega]
    exact s.first
  by_cases h' : j < x+5
  · exact s.units anc hj h'
  · exact r.units ax (by omega) hj'

end Hiccup
