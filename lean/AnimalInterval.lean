/-
Two sites added on the right of a finite interval yield a short recurrence.
Within the old interval, all neighbors of the penultimate site are adjacent
to all neighbors of the last one.
-/
import AnimalExclusion

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries
open scoped Classical

def U : PS := 1 + X

variable {d n k : ℕ} {I B : Row}

/-- Forbid a terminal interval of k sites, leaving n sites unrestricted. -/
theorem top_empty (d : ℕ) (limit : ∀ i < n+k, i ∈ B ↔ n ≤ i) :
    part d (range (n+k)) ∅ B = U^k * Z d n := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    unfold Z part
    apply sum_congr rfl
    intro I hI
    have h : Disjoint I B := by
      apply disjoint_left.mpr
      intro i hi e
      have bound := mem_range.mp ((mem_powerset.mp hI) hi)
      exact (Nat.not_le.mpr bound) ((limit _ bound).mp e)
    simp [atom,h]
  | succ k ih =>
    have ban := (limit (n+k) (by omega)).mpr (by omega)
    have prev := ih (fun i hi => limit i (by omega))
    rw [← Nat.add_assoc,range_add_one,part_insert _ _ _ (notMem_range_self),
      if_neg (notMem_empty _),if_pos ban,add_zero,prev,pow_succ',mul_assoc]
    rfl

theorem no_both (sub : I ⊆ range n) (h : Free d I) :
    Disjoint I (nbr d {n}) ∨ Disjoint I (nbr d {n+1}) := by
  by_contra! bad
  obtain ⟨a,ha,ea⟩ := not_disjoint_iff.mp bad.1
  obtain ⟨b,hb,eb⟩ := not_disjoint_iff.mp bad.2
  have := mem_range.mp (sub ha)
  have := mem_range.mp (sub hb)
  have left := mem_nbr_singleton.mp ea
  have right := mem_nbr_singleton.mp eb
  apply h a ha b hb
  unfold Adj at *
  omega

theorem neighbor_pair (d n : ℕ) :
    part d (range n) ∅ (nbr d {n}) + part d (range n) ∅ (nbr d {n+1}) =
      Z d n + part d (range n) ∅ (nbr d {n} ∪ nbr d {n+1}) := by
  unfold Z part
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro I hI
  by_cases f : Free d I
  · rcases no_both (mem_powerset.mp hI) f with left|right
    · simp [atom,disjoint_union_right,left]
    · simp [atom,disjoint_union_right,right,add_comm]
  · simp [atom,f]

theorem neighbor_pair_val (d n : ℕ) (odd : d%2=1) :
    part d (range (n+d)) ∅ (nbr d {n+d}) +
    part d (range (n+d)) ∅ (nbr d {n+d+1}) =
      Z d (n+d) + U^d * Z d n := by
  rw [neighbor_pair]
  congr 1
  apply top_empty
  intro i hi
  rw [mem_union,mem_nbr_singleton,mem_nbr_singleton]
  unfold Adj
  omega

theorem Z_pair (d n : ℕ) (odd : d%2=1) :
    Z d (n+2) = U^2 * Z d n -
      X*U*(part d (range n) ∅ (nbr d {n}) + part d (range n) ∅ (nbr d {n+1})) := by
  have h : n ∈ nbr d {n+1} := mem_nbr_singleton.mpr (by unfold Adj; omega)
  unfold Z U
  rw [range_add_one,part_insert _ _ _ (notMem_range_self)]
  simp only [notMem_empty,if_false,erase_empty,empty_union]
  rw [range_add_one,part_insert _ _ _ (notMem_range_self),
    part_insert _ _ (nbr d {n+1}) (notMem_range_self),if_pos h]
  simp only [notMem_empty,if_false,erase_empty,empty_union]
  ring

theorem Z_step (d n : ℕ) (odd : d%2=1) :
    Z d (n+d+2) = U*Z d (n+d) - X*U^(d+1)*Z d n := by
  rw [Z_pair d _ odd,neighbor_pair_val d n odd,pow_succ]
  unfold U
  ring

end HalfAnimals
