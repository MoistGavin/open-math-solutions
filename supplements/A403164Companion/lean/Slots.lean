import RowOrder
import Shape
import Mathlib.Algebra.BigOperators.Fin

/-! At most two roles occupy any row. The choice of one subset of
the row therefore specifies the entire interleaving. -/
namespace IncCycles.Placement
open Finset

def pick (d : Bool) (i : Fin 13) (b : Bool) : Option Role :=
  match d,i.val,b with
  | false, 0, false => some .L
  | false, 1, false => some .A
  | false, 2, true => some .Y
  | false, 2, false => some .H
  | false, 3, false => some .B
  | false, 4, false => some .K
  | false, 4, true => some .T
  | false, 5, false => some .C
  | false, 6, false => some .R
  | false, 7, false => some .P
  | false, 8, true => some .PT
  | false, 9, false => some .Q
  | false, 10, false => some .QT
  | false, 11, false => some .D
  | false, 12, false => some .E
  | false, 12, true => some .F
  | true, 0, false => some .L
  | true, 1, false => some .A
  | true, 2, true => some .Y
  | true, 2, false => some .P
  | true, 3, false => some .D
  | true, 4, false => some .H
  | true, 5, false => some .E
  | true, 6, true => some .PT
  | true, 6, false => some .Q
  | true, 7, false => some .B
  | true, 8, false => some .K
  | true, 9, false => some .C
  | true, 10, true => some .T
  | true, 10, false => some .QT
  | true, 11, true => some .F
  | true, 12, false => some .R
  | _, _, _ => none

theorem pick_role : ∀ d u, pick d (row d u) (lane u) = some u := by decide

set_option maxHeartbeats 800000 in
theorem pick_ok : ∀ d i b u, pick d i b = some u → row d u = i ∧ lane u = b := by decide

def slot (d : Bool) (a : Shape) (i : Fin 13) (b : Bool) : ℕ :=
  (pick d i b).elim 0 (mass d a)

def length (d : Bool) (a : Shape) (i : Fin 13) :=
  slot d a i true + slot d a i false

def choices (d : Bool) (a : Shape) :=
  ∏ i, (length d a i).choose (slot d a i true)

variable {d : Bool} {a : Shape} {α : Type*} [Fintype α] {l : α → Role}

def rows (d : Bool) (l : α → Role) (x : α) := row d (l x)

def marked (d : Bool) (l : α → Role) (i : Fin 13) (b : Bool) :=
  (stripe (rows d l) i).filter (fun x => lane (l x) = b)

@[simp] theorem mem_marked {i : Fin 13} {b : Bool} {x : α} :
    x ∈ marked d l i b ↔ row d (l x) = i ∧ lane (l x) = b := by
  simp [marked,rows]

theorem role_of_marked {i : Fin 13} {b : Bool} {x : α} (h : x ∈ marked d l i b) :
    pick d i b = some (l x) := by
  obtain ⟨rfl,rfl⟩ := mem_marked.mp h
  exact pick_role d _

theorem marked_occ (d : Bool) (l : α → Role) (u : Role) :
    (marked d l (row d u) (lane u)).card = occ l u := by
  apply congrArg Finset.card
  ext x
  rw [mem_marked,mem_filter]
  exact ⟨fun h => ⟨mem_univ _, code_inj _ _ _ h.1 h.2⟩,
    fun h => by rw [h.2]; exact ⟨rfl,rfl⟩⟩

theorem Sized.marked (hs : Sized d a l) (i : Fin 13) (b : Bool) :
    (Placement.marked d l i b).card = slot d a i b := by
  unfold slot
  cases h : pick d i b with
  | none =>
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have he := role_of_marked hx
    rw [h] at he
    contradiction
  | some u =>
    obtain ⟨rfl,rfl⟩ := pick_ok _ _ _ _ h
    rw [marked_occ,hs]
    rfl

theorem Sized.length (hs : Sized d a l) (i : Fin 13) :
    (stripe (rows d l) i).card = Placement.length d a i := by
  rw [Placement.length,← hs.marked,← hs.marked]
  have eq := card_filter_add_card_filter_not (s := stripe (rows d l) i)
    (fun x => lane (l x) = true)
  simpa [Placement.marked] using eq.symm

theorem Sized.total (hs : Sized d a l) : ∑ i, Placement.length d a i = Fintype.card α := by
  simp_rw [← hs.length]
  exact row_sum _

end IncCycles.Placement
