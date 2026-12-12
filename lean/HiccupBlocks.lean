/-
The tail of a generation. Index j corresponds to a descending list of
spacings j+8, j+6, … down to 10 or 11, then 5 for odd j, then 4 and 3.
-/
import HiccupSpacings
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false
namespace Hiccup

def extent : ℕ → ℕ
  | 0 => 7
  | 1 => 12
  | j+2 => j+10 + extent j

def Tail : ℕ → ℕ → Prop
  | x,0 => Span x 4 ∧ Span (x+4) 3
  | x,1 => Span x 5 ∧ Span (x+5) 4 ∧ Span (x+9) 3
  | x,j+2 => Span x (j+10) ∧ Tail (x+(j+10)) j

/-- Integer form of extent j = floor((j+9)^2 / 4) - 13. -/
theorem extent_squares (j : ℕ) :
    4 * extent j + 52 ≤ (j+9)^2 ∧ (j+9)^2 ≤ 4 * extent j + 53 := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j ih _ =>
    rw [extent]
    constructor <;> nlinarith [ih.1,ih.2]

theorem extent_pos (j : ℕ) : 7 ≤ extent j := by
  induction j using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more j _ _ => rw [extent]; omega

variable {x y j d t : ℕ}

theorem Tail.endpoints (h : Tail x j) :
    Hit (x+extent j-1) ∧ Hit (x+extent j-2) ∧ Hole (x+extent j) := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero =>
    rw [extent]
    have s := h.2
    exact ⟨s.inside _ (by omega) (by omega),s.inside _ (by omega) (by omega),s.last⟩
  | one =>
    rw [extent]
    have s := h.2.2
    exact ⟨s.inside _ (by omega) (by omega),s.inside _ (by omega) (by omega),s.last⟩
  | more j ih _ =>
    rw [extent,← Nat.add_assoc]
    exact ih h.2

theorem Span.finish (s : Span x 3) (anc : Anchor x x) (e : Event x y)
    (hit : Hit (x+3+1)) :
    Span y 4 ∧ Span (y+4) 3 ∧ Event (x+3+2) (y+7) := by
  have first := s.copy anc e (by decide) (by decide)
  rw [show x+3-x+1=4 by omega] at first
  have last : a (x+3+2) = a (x+3+2-1)+2 :=
    jump_far (by omega) (by rw [show x+3+2-2=x+3 by omega]; exact s.last)
      (by rw [show x+3+2-5=x by omega]; exact s.first)
  have second := emit first.2 (by omega) (by
    intro i hi hi'
    rw [show i=x+3+1 by omega]
    exact both (by omega) hit (s.inside _ (by omega) (by omega))) last
  rw [show x+3+2-(x+3)+1=3 by omega] at second
  exact ⟨first.1,second⟩

/-- Copying an entire tail raises its index by one. -/
theorem Tail.next (h : Tail x j) (anc : Anchor x x) (e : Event x y)
    (hit : Hit (x + extent j + 1)) :
    Tail y (j+1) ∧ Event (x+extent j+2) (y+extent (j+1)) := by
  induction j using Nat.twoStepInduction generalizing x y with
  | zero =>
    have first := h.1.copy anc e (by decide) (by decide)
    rw [show x+4-x+1=5 by omega] at first
    have last := h.2.finish (h.1.anchor anc.lower (by decide)) first.2 hit
    exact ⟨⟨first.1,last.1,last.2.1⟩,last.2.2⟩
  | one =>
    have first := h.1.join h.2.1 anc e (by decide) (by decide)
    rw [show x+5+4-x+1=10 by omega] at first
    have last := h.2.2.finish (h.2.1.anchor (by omega) (by decide)) first.2 hit
    exact ⟨⟨first.1,last.1,last.2.1⟩,last.2.2⟩
  | more j ih _ =>
    have first := h.1.copy anc e (by omega) (by omega)
    rw [show x+(j+10)-x+1=j+1+10 by omega] at first
    rw [extent,← Nat.add_assoc] at hit
    have last := ih h.2 (h.1.anchor anc.lower (by omega)) first.2 hit
    rw [extent,← Nat.add_assoc,show extent (j+2+1)=j+1+10+extent (j+1) by rfl,
      ← Nat.add_assoc y]
    exact ⟨⟨first.1,last.1⟩,last.2⟩

/-- Every integer in the interval has a missing integer within L steps
to its right, possibly the integer itself. -/
def Dense (x y L : ℕ) : Prop :=
  ∀ i, x ≤ i → i ≤ y → ∃ q, Hole q ∧ i ≤ q ∧ q ≤ i+L

theorem Dense.weaken {L M : ℕ} (h : Dense x y L) (le : L ≤ M) : Dense x y M := by
  intro i hi hi'
  obtain ⟨q,hq,r,s⟩ := h i hi hi'
  exact ⟨q,hq,r,by omega⟩

theorem Dense.concat {z L : ℕ} (h : Dense x y L) (g : Dense y z L) : Dense x z L := by
  intro i hi hi'
  by_cases p : i ≤ y
  · exact h i hi p
  · exact g i (by omega) hi'

theorem Span.dense (s : Span x d) {L : ℕ} (h : d ≤ L) : Dense x (x+d) L :=
  fun _ _ _ => ⟨x+d,s.last,by omega,by omega⟩

theorem Tail.dense (h : Tail x j) : Dense x (x+extent j) (j+8) := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => exact (h.1.dense (by decide)).concat (h.2.dense (by decide))
  | one =>
    exact (h.1.dense (by decide)).concat
      ((h.2.1.dense (by decide)).concat (h.2.2.dense (by decide)))
  | more j ih _ =>
    rw [extent,← Nat.add_assoc]
    exact (h.1.dense (by omega)).concat ((ih h.2).weaken (by omega))

theorem Tail.large (h : Tail x j) (hj : 2 ≤ j) : Span x (j+8) := by
  obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
  subst j
  rw [show k+2+8 = k+10 by omega]
  exact h.1

end Hiccup
