/-
Executable random access to A403092. Each search halves a bracket or doubles
the era parameter. No implicit traversal of the descending tail is needed.
-/
import HiccupTailIndex

set_option autoImplicit false
namespace Hiccup

variable {n z r j t k : ℕ}

/-- Constant number of integer operations to reach the next anchor. -/
def fastZ (z r j : ℕ) := z+(j+9)^2/4+r-8

theorem fastZ_eq (z r j : ℕ) : fastZ z r j = nextZ z r j := by
  unfold fastZ nextZ
  have := extent_squares j
  omega

def readAt (z r j k : ℕ) :=
  if k < r+4 then z+1+k else tailAt (z+(r+5)) j (k-(r+4))

theorem Round.read (h : Round z r j) (e : a t=z+1) (ht : 1≤t)
    (hu : a (t+k) ≤ nextZ z r j) : a (t+k) = readAt z r j k := by
  rw [readAt]
  split
  · exact h.clock.read e (by omega)
  · have e' : a (t+(r+4)) = z+(r+5)+1 := h.clock.advance e ht (by omega)
    rw [show t+k=t+(r+4)+(k-(r+4)) by omega] at hu ⊢
    exact h.tail.read e' (by omega) hu

/-- Index 0 is a sentinel. The original one-based rule supplies indices 1 to 70. -/
def lookup (n : ℕ) :=
  if n<71 then a n else
  let g := generation n
  let z := g.1
  let r := g.2.1
  let j := g.2.2
  readAt (fastZ z r j) (nextR r j) (nextJ r j) (n-(z+2))

theorem Round.lookup_eq (h : Round z r j) (hl : z+2 ≤ n) (hu : n < nextZ z r j+2) :
    readAt (fastZ z r j) (nextR r j) (nextJ r j) (n-(z+2)) = a n := by
  rw [fastZ_eq]
  have bound := strict hu
  rw [h.next.event.after] at bound
  have k : z+2+(n-(z+2))=n := by omega
  rw [← h.next.read (k:=n-(z+2)) h.event.after (by omega) (by rw [k]; omega),k]

/-- Correctness for every index of the original recurrence. -/
theorem lookup_eq (n : ℕ) : lookup n = a n := by
  rw [lookup]
  split
  · rfl
  · obtain ⟨h,l,u⟩ := generation_spec (n:=n) (by omega)
    exact h.lookup_eq l u

end Hiccup
