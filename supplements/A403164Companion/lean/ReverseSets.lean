import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Avoidance

/-!
A 123-avoiding permutation is decreasing separately on both sides of the
anti-diagonal. In an involution each of these two sets must reverse itself.
The finite-set construction is also used for the diagonal cells.
-/
namespace IncCycles
open Finset

variable {α : Type*} [LinearOrder α]

def reverseIn (s : Finset α) (x : α) (h : x ∈ s) : α :=
  (s.orderIsoOfFin rfl (((s.orderIsoOfFin rfl).symm ⟨x,h⟩).rev)).val

theorem reverseIn_mem {s : Finset α} {x : α} (h : x ∈ s) : reverseIn s x h ∈ s :=
  (s.orderIsoOfFin rfl (((s.orderIsoOfFin rfl).symm ⟨x,h⟩).rev)).property

theorem reverseIn_invol {s : Finset α} {x : α} (h : x ∈ s) :
    reverseIn s (reverseIn s x h) (reverseIn_mem h) = x := by
  let e := s.orderIsoOfFin rfl
  change (e (e.symm (e (e.symm ⟨x,h⟩).rev)).rev).val = x
  rw [e.symm_apply_apply,Fin.rev_rev,e.apply_symm_apply]

theorem reverseIn_anti {s : Finset α} {x y : α} (hx : x ∈ s) (hy : y ∈ s) (h : x < y) :
    reverseIn s y hy < reverseIn s x hx := by
  let e := s.orderIsoOfFin rfl
  have h' : (⟨x,hx⟩ : s) < ⟨y,hy⟩ := h
  exact e.strictMono (Fin.rev_lt_rev.mpr (e.symm.strictMono h'))

theorem reverseIn_unique {s : Finset α} (f : α → α)
    (into : ∀ x ∈ s, f x ∈ s)
    (down : ∀ x ∈ s, ∀ y ∈ s, x < y → f y < f x)
    (x : α) (h : x ∈ s) : f x = reverseIn s x h := by
  let e := s.orderIsoOfFin rfl
  let g : Fin s.card → α := fun i => f (e i.rev)
  have he : g = s.orderEmbOfFin rfl := by
    apply Finset.orderEmbOfFin_unique
    · intro i
      exact into _ (e i.rev).property
    · intro i j hij
      exact down _ (e j.rev).property _ (e i.rev).property
        (e.strictMono (Fin.rev_lt_rev.mpr hij))
  have eq := congrFun he (e.symm ⟨x,h⟩).rev
  change f (e (e.symm ⟨x,h⟩).rev.rev).val = reverseIn s x h at eq
  rwa [Fin.rev_rev,e.apply_symm_apply] at eq

variable {n : ℕ}

def twoReversals (s : Finset (Fin n)) (x : Fin n) : Fin n :=
  if h : x ∈ s then reverseIn s x h else reverseIn sᶜ x (mem_compl.mpr h)

theorem on_side {s : Finset (Fin n)} {x : Fin n} (h : x ∈ s) :
    twoReversals s x = reverseIn s x h := dif_pos h

theorem off_side {s : Finset (Fin n)} {x : Fin n} (h : x ∈ sᶜ) :
    twoReversals s x = reverseIn sᶜ x h := dif_neg (mem_compl.mp h)

theorem twoReversals_invol (s : Finset (Fin n)) : Function.Involutive (twoReversals s) := by
  intro x
  by_cases h : x ∈ s
  · rw [on_side h,on_side (reverseIn_mem h),reverseIn_invol]
  · have hh := mem_compl.mpr h
    rw [off_side hh,off_side (reverseIn_mem hh),reverseIn_invol]

def assemble (s : Finset (Fin n)) : Equiv.Perm (Fin n) :=
  ⟨twoReversals s,twoReversals s,twoReversals_invol s,twoReversals_invol s⟩

theorem assemble_invol (s : Finset (Fin n)) (x : Fin n) : assemble s (assemble s x) = x :=
  twoReversals_invol s x

theorem assemble_preserves (s : Finset (Fin n)) (x : Fin n) :
    assemble s x ∈ s ↔ x ∈ s := by
  change twoReversals s x ∈ s ↔ _
  by_cases h : x ∈ s
  · rw [on_side h]
    exact iff_of_true (reverseIn_mem h) h
  · have hh := mem_compl.mpr h
    rw [off_side hh]
    exact iff_of_false (mem_compl.mp (reverseIn_mem hh)) h

theorem assemble_anti {s : Finset (Fin n)} {x y : Fin n} (h : x < y)
    (e : x ∈ s ↔ y ∈ s) : assemble s y < assemble s x := by
  change twoReversals s y < twoReversals s x
  by_cases h₁ : x ∈ s
  · rw [on_side (e.mp h₁),on_side h₁]
    exact reverseIn_anti _ _ h
  · rw [off_side (mem_compl.mpr (mt e.mpr h₁)),off_side (mem_compl.mpr h₁)]
    exact reverseIn_anti _ _ h

theorem assemble_avoids (s : Finset (Fin n)) : Avoids (assemble s) := by
  intro i j k hij hjk h₁ h₂
  have ne₁ : ¬(i ∈ s ↔ j ∈ s) := fun h => h₁.not_gt (assemble_anti hij h)
  have ne₂ : ¬(j ∈ s ↔ k ∈ s) := fun h => h₂.not_gt (assemble_anti hjk h)
  have eq : i ∈ s ↔ k ∈ s := by
    by_cases a : i ∈ s <;> by_cases b : j ∈ s <;> by_cases c : k ∈ s <;>
      simp_all only [false_iff,true_iff,not_false_eq_true,not_true_eq_false]
  exact (lt_trans h₁ h₂).not_gt (assemble_anti (lt_trans hij hjk) eq)

end IncCycles
