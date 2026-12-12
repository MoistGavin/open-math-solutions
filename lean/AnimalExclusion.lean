/-
Inclusion-exclusion converts finite independent sets into a layer recursion
matching the one for directed animals.
-/
import AnimalPartition

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries
open scoped Classical

variable {V I S B : Row} {d x : ℕ}

theorem part_diff (d : ℕ) (V S B : Row) (x : ℕ) :
    part d V S (insert x B) = part d V S B - part d V (insert x S) B := by
  unfold part
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro I _
  by_cases h : x∈I <;> simp [atom,h,insert_subset_iff]

theorem exclusion (d : ℕ) (V : Row) (dis : Disjoint S B) :
    part d V S B = ∑ T ∈ B.powerset, (-1)^T.card * part d V (S∪T) ∅ := by
  induction B using Finset.induction_on generalizing S with
  | empty => simp
  | @insert x B hx ih =>
    have sd := disjoint_insert_right.mp dis
    have more : Disjoint (insert x S) B := disjoint_insert_left.mpr ⟨hx,sd.2⟩
    rw [part_diff,ih sd.2,ih more,sum_powerset_insert hx,sub_eq_add_neg,← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro T ht
    have hx' : x∉T := fun e => hx ((mem_powerset.mp ht) e)
    rw [card_insert_of_notMem hx',pow_succ,union_insert,insert_union]
    ring

def signed (d : ℕ) (V S : Row) := (-1)^S.card * part d V S ∅

theorem signed_step (sub : S ⊆ V) (hs : Free d S) :
    signed d V S = X^S.card * ∑ T ∈ (nbr d S).powerset, signed d V T := by
  rw [signed,occupied sub hs,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,
    exclusion d V (show Disjoint (∅ : Row) (nbr d S) by simp)]
  simp only [empty_union,signed]

theorem constant_Z (d n : ℕ) : constantCoeff (Z d n) = 1 := by
  unfold Z part
  rw [map_sum,Finset.sum_eq_single ∅]
  · have h : Free d ∅ := by simp [Free]
    simp [atom,h,weight]
  · intro I _ h
    have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
    unfold atom
    split
    · simp [weight,zero_pow (ne_of_gt pos)]
    · exact map_zero _
  · simp

theorem unit_Z (d n : ℕ) : IsUnit (Z d n) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,constant_Z]
  exact isUnit_one

end HalfAnimals
