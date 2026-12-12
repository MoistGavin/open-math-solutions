/-
OEIS A332765. A permutation of the first t primes is given by its
index map on 0,...,t-1. The maximum adjacent product is minimized by
the alternating order recorded by Ivan N. Ianakiev. Gus Wiseman's
largest-squarefree-semiprime description is exactly onset t.
-/
import PrimeSupportOnsets

set_option autoImplicit false
namespace PrimeSupport
open Finset

/-- Only the first t positions are read. Surjectivity between these
two t-element sets forces the indices to be distinct. -/
def Permutation (t : ℕ) (u : ℕ → ℕ) : Prop :=
  (range t).image u = range t

theorem Permutation.inj {t : ℕ} {u : ℕ → ℕ} (h : Permutation t u) :
    Set.InjOn u ↑(range t) := card_image_iff.mp (congrArg Finset.card h)

theorem Permutation.lt {t i : ℕ} {u : ℕ → ℕ} (h : Permutation t u) (hi : i < t) :
    u i < t := by
  have hu := mem_image_of_mem u (mem_range.mpr hi)
  rw [h] at hu
  exact mem_range.mp hu

theorem Permutation.onto {t a : ℕ} {u : ℕ → ℕ} (h : Permutation t u) (ha : a < t) :
    ∃ c < t, u c = a := by
  have ha' : a ∈ (range t).image u := h.symm ▸ mem_range.mpr ha
  obtain ⟨i,hi,he⟩ := mem_image.mp ha'
  exact ⟨i,mem_range.mp hi,he⟩

theorem mkPermutation {t : ℕ} {u : ℕ → ℕ} (hmap : ∀ i < t, u i < t)
    (hinj : ∀ i < t, ∀ j < t, u i = u j → i = j) : Permutation t u := by
  apply eq_of_subset_of_card_le
  · exact image_subset_iff.mpr fun i hi => mem_range.mpr (hmap i (mem_range.mp hi))
  · exact (card_image_of_injOn (s := range t) (f := u)
      (fun i hi j hj => hinj i (mem_range.mp hi) j (mem_range.mp hj))).ge

theorem zig_perm (t : ℕ) : Permutation t (zig t) :=
  mkPermutation (fun _ hi => zig_lt le_rfl hi) (fun _ _ _ _ he => zig_inj t he)

noncomputable def pathCost (t : ℕ) (u : ℕ → ℕ) :=
  (range (t-1)).sup fun i => P (u i) * P (u (i+1))

noncomputable def line (t : ℕ) :=
  sInf {x : ℕ | ∃ u, Permutation t u ∧ pathCost t u = x}

theorem path_edge {t i : ℕ} (u : ℕ → ℕ) (hi : i+1 < t) :
    P (u i) * P (u (i+1)) ≤ pathCost t u :=
  le_sup (s := range (t-1)) (f := fun j => P (u j) * P (u (j+1)))
    (mem_range.mpr (show i < t-1 by omega))

theorem zig_optimal (t : ℕ) : pathCost t (zig t) ≤ onset t := by
  apply Finset.sup_le_iff.mpr
  intro i hi
  have hi' := mem_range.mp hi
  have hf := (onset_le (onset t) t).mp le_rfl
  exact hf.adjacent (i := i+1) (Nat.succ_pos _) (by omega)

/-- For complementary indices a<b choose the position c of index a.
If their product exceeds the cost, every position of rank at least b
must have a neighbor of rank below a on the way to c. These neighbors
are distinct, as the only possible collision would be at c itself. -/
theorem path_pair {t a b : ℕ} {u : ℕ → ℕ} (hu : Permutation t u)
    (hab : a < b) (hsum : a+b+1 = t) : P a * P b ≤ pathCost t u := by
  by_contra! hbad
  obtain ⟨c,hc,hca⟩ := hu.onto (a := a) (by omega)
  let H := (range t).filter fun i => b ≤ u i
  have hcard : #H = a+1 := by
    have him : H.image u = Ico b t := by
      change ((range t).filter fun i => b ≤ u i).image u = _
      rw [← filter_image (p := fun j => b ≤ j),hu]
      ext i
      simp [and_comm]
    have hinj : Set.InjOn u ↑H := fun _ hi _ hj => hu.inj (mem_filter.mp hi).1
      (mem_filter.mp hj).1
    rw [← card_image_of_injOn hinj, him, Nat.card_Ico]
    omega
  let f := fun i : ℕ => if i < c then i+1 else i-1
  have off (i) (hi : i ∈ H) : i ≠ c := by
    intro h
    have hib := (mem_filter.mp hi).2
    rw [h,hca] at hib
    omega
  have low (i) (hi : i ∈ H) : f i < t ∧ u (f i) < a := by
    obtain ⟨hit,hib⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hit
    have hne := off i hi
    have hprod : P (u (f i)) * P (u i) ≤ pathCost t u := by
      unfold f
      split
      · rw [Nat.mul_comm]
        exact path_edge u (by omega)
      · have h := path_edge (t := t) (i := i-1) u (by omega)
        rwa [show i-1+1 = i by omega] at h
    refine ⟨by unfold f; split <;> omega, ?_⟩
    by_contra! hau
    exact hbad.not_ge
      ((Nat.mul_le_mul (monoP.monotone hau) (monoP.monotone hib)).trans hprod)
  have hcap : #H ≤ #(range a) := by
    refine card_le_card_of_injOn (fun i => u (f i))
      (fun i hi => mem_range.mpr (low i hi).2) ?_
    intro i hi j hj he
    have he' := hu.inj (mem_range.mpr (low i hi).1) (mem_range.mpr (low j hj).1) he
    have hne : f i ≠ c := by
      have hi' := (low i hi).2
      intro h
      rw [h,hca] at hi'
      omega
    have hi' := off i hi
    have hj' := off j hj
    unfold f at he' hne
    split_ifs at he' hne <;> omega
  rw [hcard,card_range] at hcap
  omega

theorem path_min {t : ℕ} {u : ℕ → ℕ} (hu : Permutation t u) :
    onset t ≤ pathCost t u :=
  (onset_le _ _).mpr fun _ _ hab hsum => path_pair hu hab hsum

theorem a332765 (t : ℕ) : line t = onset t := by
  have h : IsLeast {x : ℕ | ∃ u, Permutation t u ∧ pathCost t u = x} (onset t) := by
    refine ⟨⟨zig t,zig_perm t,le_antisymm (zig_optimal t) (path_min (zig_perm t))⟩,?_⟩
    rintro x ⟨u,hu,rfl⟩
    exact path_min hu
  exact h.csInf_eq

/-- A400042 is the generalized inverse of A332765. -/
theorem line_inverse {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) :
    line t ≤ n ↔ t ≤ value n := by
  rw [a332765,onset_iff hn ht]

end PrimeSupport
