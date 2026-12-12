/-
Literal ternary word definition of A321839. For prefixes to have a valid
completion, no letter can appear twice before an earlier letter appears.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.List.Count

set_option autoImplicit false
namespace TernaryPrefixes

inductive Letter where
  | a | b | c
  deriving DecidableEq

abbrev Word := List Letter

structure Tally where
  a : ℕ
  b : ℕ
  c : ℕ

def start : Tally := ⟨0,0,0⟩

def bump (s : Tally) : Letter → Tally
  | .a => ⟨s.a+1,s.b,s.c⟩
  | .b => ⟨s.a,s.b+1,s.c⟩
  | .c => ⟨s.a,s.b,s.c+1⟩

def read (s : Tally) (w : Word) : Tally :=
  ⟨s.a+w.count .a,s.b+w.count .b,s.c+w.count .c⟩

/-- Every letter occurs. -/
def Full (s : Tally) := 0 < s.a ∧ 0 < s.b ∧ 0 < s.c

/-- The prefix constraint on the three ordered pairs of letters. -/
def Ordered (s : Tally) := (s.a=0 ∨ s.b ≤ s.a) ∧
  (s.a=0 ∨ s.c ≤ s.a) ∧ (s.b=0 ∨ s.c ≤ s.b)

/-- The words counted by A321839. -/
def Valid (w : Word) :=
  Full (read start w) ∧ ∀ u : Word, u <+: w → Ordered (read start u)

noncomputable def count (n : ℕ) := Nat.card {w : Word // w.length=n ∧ Valid w}

def Viable (s : Tally) := s.b ≤ max 1 s.a ∧ s.c ≤ max 1 s.b

instance (s : Tally) : Decidable (Viable s) := by unfold Viable; infer_instance
instance (s : Tally) : Decidable (Full s) := by unfold Full; infer_instance

def Completes (s : Tally) : Word → Prop
  | [] => Viable s ∧ Full s
  | i::w => Viable s ∧ Completes (bump s i) w

variable {s : Tally} {w : Word}

theorem Completes.viable (h : Completes s w) : Viable s := by
  cases w <;> exact h.1

theorem Viable.ordered (h : Viable s) : Ordered s := by
  unfold Ordered
  unfold Viable at h
  omega

theorem viable_before {i : Letter} (own : Ordered s) (next : Viable (bump s i)) :
    Viable s := by
  unfold Ordered at own
  cases i <;> simp only [Viable,bump] at next ⊢ <;> omega

@[simp] theorem read_nil (s : Tally) : read s [] = s := by simp [read]

@[simp] theorem read_cons (s : Tally) (i : Letter) (w : Word) :
    read s (i::w) = read (bump s i) w := by
  cases i <;> simp [read,bump,add_comm,add_left_comm]

theorem completion_iff (s : Tally) (w : Word) :
    Completes s w ↔ Full (read s w) ∧ ∀ u : Word, u <+: w → Ordered (read s u) := by
  induction w generalizing s with
  | nil =>
    simp [Completes]
    unfold Viable Ordered Full
    omega
  | cons i w ih =>
    rw [Completes,ih,read_cons]
    constructor
    · rintro ⟨vi,full,ord⟩
      refine ⟨full,?_⟩
      intro u mem
      cases u with
      | nil => simpa using vi.ordered
      | cons j u =>
        obtain ⟨v,hv⟩ := mem
        obtain ⟨rfl,e⟩ := List.cons.inj hv
        rw [read_cons]
        exact ord _ ⟨v,e⟩
    · rintro ⟨full,ord⟩
      have own : Ordered s := by simpa using ord [] ⟨i::w,rfl⟩
      have tail : ∀ u : Word, u <+: w → Ordered (read (bump s i) u) := by
        rintro u ⟨v,hv⟩
        rw [← read_cons]
        exact ord _ ⟨v,congrArg (List.cons i) hv⟩
      exact ⟨viable_before own ((ih _).mpr ⟨full,tail⟩).viable,full,tail⟩

theorem valid_iff (w : Word) : Valid w ↔ Completes start w := (completion_iff _ _).symm

end TernaryPrefixes
