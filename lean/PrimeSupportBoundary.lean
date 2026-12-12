/-
The partition sequence A227568, starting from the definition. Its
formula is already recorded on OEIS. The related existence assertion
in A227345 has also been formalized independently at Left to Solve.
This proof is included to make the comparison self-contained.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Sqrt
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace PrimeSupport.Partition
open Finset

/-- A finite set of positive integers is a partition into distinct parts. -/
def HasSum (S : Finset ℕ) (m : ℕ) : Prop :=
  0 ∉ S ∧ ∑ x ∈ S, x = m

def boundary (S : Finset ℕ) : Finset ℕ :=
  S.filter fun x => ¬ (x-1 ∈ S ∧ x+1 ∈ S)

def sizes (m : ℕ) : Set ℕ :=
  {k | ∃ S, HasSum S m ∧ #(boundary S) = k}

noncomputable def largest (m : ℕ) : ℕ := sSup (sizes m)

/-- The leftmost possible boundary points are 1,2,4,5,7,8,... -/
def basePart (i : ℕ) := i + i/2 + 1
def cost (k : ℕ) := ∑ i ∈ range k, basePart i

theorem cost_formula (k : ℕ) : 4 * cost k = 3*k*k + k%2 := by
  induction k using Nat.twoStepInduction with
  | zero => simp [cost]
  | one => simp [cost,basePart]
  | more k ih _ =>
    have hrec : cost (k+2) = cost k + (3*k+3) := by
      unfold cost
      rw [sum_range_succ, sum_range_succ]
      unfold basePart
      omega
    rw [hrec, Nat.mul_add, ih, show (k+2)%2 = k%2 by omega]
    ring

theorem sorted_lower (S : Finset ℕ) (h0 : 0 ∉ S) (i : ℕ)
    (hi : i < #(boundary S)) :
    basePart i ≤ (boundary S).orderEmbOfFin rfl ⟨i,hi⟩ := by
  let e := (boundary S).orderEmbOfFin rfl
  have inB (j) : e j ∈ boundary S := orderEmbOfFin_mem _ _ j
  have inS (j) := (mem_filter.mp (inB j)).1
  have pos (j) : 1 ≤ e j := Nat.pos_of_ne_zero (fun h => h0 (h ▸ inS j))
  change basePart i ≤ e ⟨i,hi⟩
  induction i using Nat.twoStepInduction with
  | zero => exact pos _
  | one =>
    have hlt := e.strictMono (show (⟨0,by omega⟩ : Fin #(boundary S)) < ⟨1,hi⟩ from Nat.zero_lt_one)
    exact Nat.succ_le_of_lt ((pos _).trans_lt hlt)
  | more i ih _ =>
    let a : Fin #(boundary S) := ⟨i,by omega⟩
    let b : Fin #(boundary S) := ⟨i+1,by omega⟩
    let c : Fin #(boundary S) := ⟨i+2,hi⟩
    have hab := e.strictMono (show a < b from Nat.lt_succ_self i)
    have hbc := e.strictMono (show b < c from Nat.lt_succ_self (i+1))
    have hgap : e a + 3 ≤ e c := by
      by_contra! h
      have hleft : e b - 1 = e a := by omega
      have hright : e b + 1 = e c := by omega
      exact (mem_filter.mp (inB b)).2 ⟨hleft.symm ▸ inS a, hright.symm ▸ inS c⟩
    have hlow : basePart i ≤ e a := ih (by omega)
    change basePart (i+2) ≤ e c
    unfold basePart at *
    omega

theorem boundary_cost (S : Finset ℕ) (h0 : 0 ∉ S) :
    cost #(boundary S) ≤ ∑ x ∈ S, x := by
  let B := boundary S
  let e := B.orderEmbOfFin rfl
  calc
    cost #B = ∑ i : Fin #B, basePart i.val := (Fin.sum_univ_eq_sum_range _ _).symm
    _ ≤ ∑ i : Fin #B, e i :=
      sum_le_sum fun i _ => sorted_lower S h0 i.val i.isLt
    _ = ∑ x ∈ B, x := by
      have he : univ.image e = B := B.image_orderEmbOfFin_univ rfl
      exact (sum_image (f := fun x => x) (s := univ) e.injective.injOn).symm.trans
        (congrArg (fun T => ∑ x ∈ T, x) he)
    _ ≤ ∑ x ∈ S, x := sum_le_sum_of_subset (filter_subset _ _)

theorem size_le {m k : ℕ} (h : k ∈ sizes m) : k ≤ Nat.sqrt (4*m/3) := by
  obtain ⟨S,⟨h0,hs⟩,rfl⟩ := h
  have hc := boundary_cost S h0
  have hf := cost_formula #(boundary S)
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide)]
  rw [show #(boundary S) * #(boundary S)*3 = 3 * #(boundary S) * #(boundary S) by ring]
  omega

/-- Add all excess to the last part. -/
def part (k d i : ℕ) := basePart i + if i = k-1 then d else 0

theorem part_inj (k d : ℕ) : Set.InjOn (part k d) ↑(range k) := by
  intro i hi j hj he
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold part basePart at he
  split_ifs at he <;> omega

theorem part_boundary (k d : ℕ) :
    boundary ((range k).image (part k d)) = (range k).image (part k d) := by
  apply filter_eq_self.mpr
  intro x hx h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  obtain ⟨i,hi,he⟩ := mem_image.mp h.1
  obtain ⟨l,hl,hf⟩ := mem_image.mp h.2
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  have hl' := mem_range.mp hl
  unfold part basePart at he hf
  split_ifs at he hf <;> omega

theorem size_mem {m k : ℕ} (hk : 1 ≤ k) (h : k ≤ Nat.sqrt (4*m/3)) : k ∈ sizes m := by
  rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide)] at h
  have hcost : cost k ≤ m := by
    have h' : 3*k*k ≤ 4*m := by nlinarith
    have := cost_formula k
    omega
  let d := m-cost k
  refine ⟨(range k).image (part k d),⟨?_,?_⟩,?_⟩
  · intro hx
    obtain ⟨i,_,hi⟩ := mem_image.mp hx
    unfold part basePart at hi
    omega
  · rw [sum_image (part_inj k d)]
    unfold part
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_range.mpr (show k-1 < k by omega))]
    exact Nat.add_sub_of_le hcost
  · rw [part_boundary,card_image_of_injOn (part_inj k d),card_range]

theorem largest_formula (m : ℕ) : largest m = Nat.sqrt (4*m/3) := by
  have hmem : Nat.sqrt (4*m/3) ∈ sizes m := by
    by_cases hm : m = 0
    · subst m
      exact ⟨∅,⟨by simp,by simp⟩,by simp [boundary]⟩
    apply size_mem _ le_rfl
    rw [Nat.le_sqrt]
    omega
  exact IsGreatest.csSup_eq (s := sizes m) ⟨hmem, fun _ h => size_le h⟩

theorem le_largest (m k : ℕ) : k ≤ largest m ↔ 3*k*k ≤ 4*m := by
  rw [largest_formula, Nat.le_sqrt, Nat.le_div_iff_mul_le (by decide),
    show k*k*3 = 3*k*k by ring]

end PrimeSupport.Partition
