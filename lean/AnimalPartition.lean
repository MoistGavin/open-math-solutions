/-
Finite exclusion sums. A set I of occupied sites has no adjacent pair.
Each occupied site contributes -X and each vacant site contributes 1+X.
-/
import AnimalSeries
import AnimalGeometry
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries
open scoped Classical

def weight (V I : Row) : PS := (-X)^I.card * (1+X)^(V.card-I.card)

def atom (d : ℕ) (V S B I : Row) : PS :=
  if Free d I ∧ S ⊆ I ∧ Disjoint I B then weight V I else 0

/-- Finite partition sum on V, requiring S occupied and B vacant. -/
def part (d : ℕ) (V S B : Row) : PS := ∑ I ∈ V.powerset, atom d V S B I

def Z (d n : ℕ) := part d (range n) ∅ ∅

variable {V I S B C : Row} {d x : ℕ}

theorem weight_out (hx : x∉V) (sub : I⊆V) :
    weight (insert x V) I = (1+X)*weight V I := by
  have := card_le_card sub
  rw [weight,weight,card_insert_of_notMem hx,
    show V.card+1-I.card=V.card-I.card+1 by omega,pow_succ]
  ring

theorem weight_in (hx : x∉V) (sub : I⊆V) :
    weight (insert x V) (insert x I) = (-X)*weight V I := by
  have hi : x∉I := fun e => hx (sub e)
  rw [weight,weight,card_insert_of_notMem hx,card_insert_of_notMem hi,
    Nat.add_sub_add_right,pow_succ]
  ring

theorem atom_out (d : ℕ) (S B : Row) (hx : x∉V) (sub : I⊆V) :
    atom d (insert x V) S B I = if x∈S then 0 else (1+X)*atom d V S B I := by
  by_cases h : x∈S
  · have bad : ¬S⊆I := fun e => hx (sub (e h))
    simp [atom,h,bad]
  · rw [if_neg h,atom,atom,weight_out hx sub]
    split <;> simp

theorem atom_in (d : ℕ) (S B : Row) (hx : x∉V) (sub : I⊆V) :
    atom d (insert x V) S B (insert x I) =
      if x∈B then 0 else (-X)*atom d V (S.erase x) (B∪nbr d {x}) I := by
  by_cases h : x∈B
  · simp [atom,h]
  · rw [if_neg h,atom,atom,weight_in hx sub]
    simp only [free_insert,subset_insert_iff,disjoint_insert_left,disjoint_union_right,
      h,not_false_eq_true,true_and,and_assoc,and_comm,and_left_comm]
    split <;> simp

theorem part_insert (d : ℕ) (S B : Row) (hx : x∉V) :
    part d (insert x V) S B =
      (if x∈S then 0 else (1+X)*part d V S B) +
      (if x∈B then 0 else (-X)*part d V (S.erase x) (B∪nbr d {x})) := by
  unfold part
  rw [sum_powerset_insert hx]
  congr 1
  · by_cases h : x∈S
    · rw [if_pos h]
      exact sum_eq_zero fun _ e => (atom_out d S B hx (mem_powerset.mp e)).trans (if_pos h)
    · rw [if_neg h,mul_sum]
      exact sum_congr rfl fun _ e => (atom_out d S B hx (mem_powerset.mp e)).trans (if_neg h)
  · by_cases h : x∈B
    · rw [if_pos h]
      exact sum_eq_zero fun _ e => (atom_in d S B hx (mem_powerset.mp e)).trans (if_pos h)
    · rw [if_neg h,mul_sum]
      exact sum_congr rfl fun _ e => (atom_in d S B hx (mem_powerset.mp e)).trans (if_neg h)

theorem part_ban (d : ℕ) (V S : Row) : part d V S ∅ = part d V S (nbr d S) := by
  apply sum_congr rfl
  intro I _
  by_cases h : Free d I ∧ S ⊆ I
  · simp [atom,h.1,h.2,h.1.disjoint h.2]
  · unfold atom
    rw [if_neg (by tauto),if_neg (by tauto)]

theorem part_condition (sub : S ⊆ V) (dis : Disjoint S B) (ban : nbr d S ⊆ B) :
    part d V S B = (-X)^S.card * part d V ∅ B := by
  induction S using Finset.induction_on generalizing V with
  | empty => simp
  | @insert x S hx ih =>
    obtain ⟨xin,inc⟩ := insert_subset_iff.mp sub
    obtain ⟨out,exc⟩ := disjoint_insert_left.mp dis
    have one : nbr d {x} ⊆ B := (nbr_mono (by simp)).trans ban
    have more : nbr d S ⊆ B := (nbr_mono (subset_insert _ _)).trans ban
    have rem : S ⊆ V.erase x := by
      intro i hi
      exact mem_erase.mpr ⟨by rintro rfl; exact hx hi,inc hi⟩
    have eq := ih rem exc more
    rw [← insert_erase xin,part_insert _ _ _ (notMem_erase _ _),
      part_insert _ ∅ _ (notMem_erase _ _),card_insert_of_notMem hx]
    simp only [mem_insert_self,if_true,if_neg out,erase_insert hx,notMem_empty,if_false,
      erase_empty,union_eq_left.mpr one,eq,pow_succ]
    ring

theorem occupied (sub : S⊆V) (hs : Free d S) :
    part d V S ∅ = (-X)^S.card * part d V ∅ (nbr d S) := by
  rw [part_ban]
  exact part_condition sub (hs.disjoint (Subset.refl _)) (Subset.refl _)

theorem part_vacant (d : ℕ) (V B : Row) (x : ℕ) :
    part d V ∅ (insert x B) = part d V ∅ B - part d V {x} B := by
  unfold part
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro I _
  by_cases h : x∈I <;> simp [atom,h]

end HalfAnimals
