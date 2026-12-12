/-
Disjoint finite enumeration by the next letter of a suffix.
-/
import TernaryWords

set_option autoImplicit false
namespace TernaryPrefixes
open Finset

def words (s : Tally) : ℕ → Finset Word
  | 0 => if Viable s ∧ Full s then {[]} else ∅
  | n+1 => if Viable s then
    ((words (bump s .a) n).image (List.cons .a) ∪
     (words (bump s .b) n).image (List.cons .b)) ∪
     (words (bump s .c) n).image (List.cons .c)
    else ∅

theorem mem_words (s : Tally) (n : ℕ) (w : Word) :
    w ∈ words s n ↔ w.length=n ∧ Completes s w := by
  induction n generalizing s w with
  | zero =>
    rw [words]
    cases w <;> split <;> simp_all [Completes]
  | succ n ih =>
    rw [words]
    by_cases h : Viable s
    · cases w with
      | nil => simp [h]
      | cons i w => cases i <;> simp [h,Completes,ih]
    · simp only [if_neg h,notMem_empty,false_iff,not_and]
      exact fun _ e => h e.viable

theorem count_eq (n : ℕ) : count n = (words start n).card := by
  let S := {w : Word | w.length=n ∧ Valid w}
  have e : S = ↑(words start n) := by
    ext w
    exact (and_congr Iff.rfl (valid_iff w)).trans (mem_words start n w).symm
  change Nat.card (↥S) = _
  rw [e,Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem cons_disjoint {i j : Letter} (ne : i ≠ j) (T U : Finset Word) :
    Disjoint (T.image (List.cons i)) (U.image (List.cons j)) := by
  apply disjoint_left.mpr
  intro w hw ew
  obtain ⟨a,_,rfl⟩ := mem_image.mp hw
  obtain ⟨b,_,eq⟩ := mem_image.mp ew
  exact ne (List.cons.inj eq).1.symm

theorem card_cons (i : Letter) (T : Finset Word) :
    (T.image (List.cons i)).card=T.card :=
  card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)

theorem card_step {s : Tally} (v : Viable s) (n : ℕ) :
    (words s (n+1)).card =
      (words (bump s .a) n).card + (words (bump s .b) n).card + (words (bump s .c) n).card := by
  rw [words,if_pos v,card_union_of_disjoint (disjoint_union_left.mpr
    ⟨cons_disjoint (by decide) _ _,cons_disjoint (by decide) _ _⟩),
    card_union_of_disjoint (cons_disjoint (by decide) _ _),card_cons,card_cons,card_cons]

theorem words_impossible {s : Tally} (v : ¬Viable s) (n : ℕ) : words s n=∅ := by
  apply eq_empty_of_forall_notMem
  intro w h
  exact v ((mem_words _ _ _).mp h).2.viable

end TernaryPrefixes
