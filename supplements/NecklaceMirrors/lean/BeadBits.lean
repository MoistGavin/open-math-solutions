import Mathlib.Data.List.Rotate
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Count
import Mathlib.Data.List.TakeDrop

/-! # Bead words and cyclic changes

A word is a list of Boolean bead colors. The closing edge is included even
for a two-bead circle. A block consists of positive runs of ones and zeros.
-/

namespace Bead

abbrev Word := List Bool

/-- Number of changes while reading a word after a specified previous color. -/
def jumps (prev : Bool) : Word → ℕ
  | [] => 0
  | c :: w => (if c = prev then 0 else 1) + jumps c w

/-- Number of adjacent changes on the circle. -/
def changes (w : Word) : ℕ := jumps (w.getLast?.getD false) w

theorem last_getD {w : Word} (h : w ≠ []) (x : Bool) :
    w.getLast?.getD x = w.getLast?.getD false := by
  cases hw : w.getLast? with
  | none => simp at hw; contradiction
  | some c => rfl

theorem jumps_append (x : Bool) (u v : Word) :
    jumps x (u ++ v) = jumps x u + jumps (u.getLast?.getD x) v := by
  induction u generalizing x with
  | nil => simp [jumps]
  | cons c u ih =>
    rw [List.cons_append, jumps, ih, jumps, Nat.add_assoc]
    cases u with
    | nil => simp
    | cons y u =>
      simp only [List.getLast?_cons_cons]
      rw [last_getD (List.cons_ne_nil y u) c, last_getD (List.cons_ne_nil y u) x]

theorem changes_swap (u v : Word) : changes (u ++ v) = changes (v ++ u) := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  unfold changes
  rw [List.getLast?_append_of_ne_nil _ hv, List.getLast?_append_of_ne_nil _ hu,
    jumps_append, jumps_append, last_getD hu (v.getLast?.getD false),
    last_getD hv (u.getLast?.getD false), Nat.add_comm]

theorem changes_rotate (w : Word) (k : ℕ) : changes (w.rotate k) = changes w := by
  rw [List.rotate_eq_drop_append_take_mod, changes_swap, List.take_append_drop]

theorem jumps_same (x : Bool) (n : ℕ) (w : Word) :
    jumps x (List.replicate n x ++ w) = jumps x w := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ, List.cons_append, jumps, if_true, Nat.zero_add, ih]

theorem jumps_new {x y : Bool} (h : x ≠ y) {n : ℕ} (hn : 0 < n) (w : Word) :
    jumps x (List.replicate n y ++ w) = 1 + jumps y w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [List.replicate_succ, List.cons_append, jumps, if_neg h.symm, jumps_same]

@[ext]
structure Block where
  ones : ℕ
  zeros : ℕ
  pos₁ : 0 < ones
  pos₀ : 0 < zeros

def Block.word (p : Block) : Word :=
  List.replicate p.ones true ++ List.replicate p.zeros false

def bits (l : List Block) : Word := l.flatMap Block.word

@[simp]
theorem bits_nil : bits [] = [] := rfl

theorem bits_cons (p : Block) (l : List Block) :
    bits (p :: l) = List.replicate p.ones true ++ (List.replicate p.zeros false ++ bits l) := by
  simp [bits, Block.word]

theorem bits_append (l m : List Block) : bits (l ++ m) = bits l ++ bits m :=
  List.flatMap_append

theorem ones_bits (l : List Block) : (bits l).count true = (l.map Block.ones).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [bits_cons, List.count_replicate, ih]

theorem zeros_bits (l : List Block) : (bits l).count false = (l.map Block.zeros).sum := by
  induction l with
  | nil => simp
  | cons p l ih => simp [bits_cons, List.count_replicate, ih]

theorem length_word (w : Word) : w.length = w.count true + w.count false := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp only [List.length_cons, List.count_cons] <;> simp <;> omega

@[simp]
theorem bits_eq_nil {l : List Block} : bits l = [] ↔ l = [] := by
  cases l with
  | nil => simp
  | cons p l => simp [bits_cons, p.pos₁.ne']

theorem bits_first {l : List Block} (hl : l ≠ []) : (bits l).head? = some true := by
  cases l with
  | nil => contradiction
  | cons p l =>
    simp only [bits_cons, List.head?_append, List.head?_replicate, if_neg p.pos₁.ne']
    rfl

theorem bits_last {l : List Block} (hl : l ≠ []) : (bits l).getLast? = some false := by
  induction l with
  | nil => contradiction
  | cons p l ih =>
    rw [bits_cons, List.getLast?_append, List.getLast?_append]
    by_cases h : l = []
    · simp [h, List.getLast?_replicate, p.pos₀.ne']
    · simp [ih h]

theorem jumps_bits (l : List Block) : jumps false (bits l) = 2*l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [bits_cons, jumps_new (by decide) p.pos₁, jumps_new (by decide) p.pos₀,
      ih, List.length_cons]
    omega

theorem changes_bits (l : List Block) : changes (bits l) = 2*l.length := by
  by_cases h : l = []
  · subst l
    rfl
  rw [changes, bits_last h]
  exact jumps_bits l

end Bead
