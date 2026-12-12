/-
Directed animals on L_(d+1), with the literal lattice sites (i,j).
Arcs go from (i,j) to (i+k,j+1) for 0 ≤ k ≤ d.
The half-plane condition is 2*i ≤ d*j.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
namespace HalfAnimals
open Finset

abbrev Row := Finset ℕ
abbrev Sites := Finset (ℕ × ℕ)

/-- A directed path from (0,0), with every vertex in A. -/
inductive Reached (d : ℕ) (A : Sites) : ℕ → ℕ → Prop where
  | source (h : (0,0) ∈ A) : Reached d A 0 0
  | step {i j k : ℕ} (reach : Reached d A i j) (hk : k ≤ d)
      (h : (i+k,j+1) ∈ A) : Reached d A (i+k) (j+1)

structure Animal (d : ℕ) (A : Sites) : Prop where
  source : (0,0) ∈ A
  half : ∀ i j, (i,j) ∈ A → 2*i ≤ d*j
  path : ∀ i j, (i,j) ∈ A → Reached d A i j

/-- The number of animals with n+1 sites. For d=3 and 5 these are
OEIS A011791 and A011792, respectively. -/
noncomputable def count (d n : ℕ) :=
  Nat.card {A : Sites // Animal d A ∧ A.card = n+1}

def Fits (d h : ℕ) (S : Row) := ∀ i ∈ S, 2*i ≤ d*h

def layer (h : ℕ) (A : Sites) : Row :=
  (A.filter fun p => p.2=h).image Prod.fst

def front (h : ℕ) (S : Row) : Sites := S.image (fun i => (i,h))
def later (h : ℕ) (A : Sites) : Sites := A.filter fun p => h < p.2

/-- A configuration with prescribed first layer S at height h. -/
structure Config (d h : ℕ) (S : Row) (A : Sites) : Prop where
  above : ∀ i j, (i,j) ∈ A → h ≤ j
  half : ∀ i j, (i,j) ∈ A → 2*i ≤ d*j
  first : ∀ i, (i,h) ∈ A ↔ i ∈ S
  parent : ∀ i j, h ≤ j → (i,j+1) ∈ A → ∃ k, (k,j) ∈ A ∧ k ≤ i ∧ i ≤ k+d

variable {d h i j : ℕ} {S T : Row} {A B : Sites}

@[simp] theorem mem_layer : i ∈ layer h A ↔ (i,h) ∈ A := by
  simp [layer]

@[simp] theorem mem_front : (i,j) ∈ front h S ↔ i ∈ S ∧ j=h := by
  simp [front,eq_comm]

@[simp] theorem mem_later : (i,j) ∈ later h A ↔ (i,j) ∈ A ∧ h<j := by
  simp [later]

@[simp] theorem card_front : (front h S).card=S.card := by
  exact card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)

theorem Reached.mem (u : Reached d A i j) : (i,j) ∈ A := by
  cases u with
  | source e => exact e
  | step _ _ e => exact e

theorem animal_iff : Animal d A ↔ Config d 0 {0} A := by
  constructor
  · intro a
    refine ⟨fun _ _ _ => Nat.zero_le _,a.half,?_,?_⟩
    · intro i
      rw [mem_singleton]
      constructor
      · intro e
        have := a.half i 0 e
        simp at this
        omega
      · rintro rfl
        exact a.source
    · intro i j _ e
      cases a.path i (j+1) e with
      | step u hk _ => exact ⟨_,u.mem,by omega,by omega⟩
  · intro a
    have start := (a.first 0).mpr (mem_singleton_self _)
    refine ⟨start,a.half,?_⟩
    intro i j e
    induction j generalizing i with
    | zero =>
      have h0 := mem_singleton.mp ((a.first i).mp e)
      subst i
      exact .source start
    | succ j ih =>
      obtain ⟨k,hk,le,hi⟩ := a.parent i j (Nat.zero_le _) e
      have w : k+(i-k)=i := by omega
      have r := Reached.step (k:=i-k) (ih k hk) (by omega) (by rw [w]; exact e)
      rw [w] at r
      exact r

theorem Config.layer_eq (a : Config d h S A) : layer h A=S := by
  ext i
  rw [mem_layer,a.first]

theorem Config.empty (a : Config d h ∅ A) : A=∅ := by
  apply eq_empty_of_forall_notMem
  rintro ⟨i,j⟩ e
  induction j generalizing i with
  | zero =>
    have h0 : h=0 := Nat.eq_zero_of_le_zero (a.above _ _ e)
    subst h
    exact notMem_empty _ ((a.first _).mp e)
  | succ j ih =>
    have := a.above _ _ e
    by_cases top : h=j+1
    · subst h
      exact notMem_empty _ ((a.first _).mp e)
    obtain ⟨k,hk,_⟩ := a.parent _ j (by omega) e
    exact ih k hk

theorem empty_config (d h : ℕ) : Config d h ∅ ∅ := by
  constructor <;> simp

theorem Config.split (a : Config d h S A) : front h S ∪ later h A=A := by
  ext ⟨i,j⟩
  rw [mem_union,mem_front,mem_later]
  constructor
  · rintro (⟨hi,rfl⟩|⟨e,_⟩)
    · exact (a.first i).mpr hi
    · exact e
  · intro e
    by_cases top : j=h
    · subst j
      exact .inl ⟨(a.first i).mp e,rfl⟩
    · exact .inr ⟨e,lt_of_le_of_ne (a.above _ _ e) (Ne.symm top)⟩

theorem Config.rest (a : Config d h S A) : Config d (h+1) (layer (h+1) A) (later h A) := by
  refine ⟨fun _ _ e => (mem_later.mp e).2,fun _ _ e => a.half _ _ (mem_later.mp e).1,?_,?_⟩
  · intro i
    simp
  · intro i j hj e
    obtain ⟨k,hk,r⟩ := a.parent i j (by omega) (mem_later.mp e).1
    exact ⟨k,mem_later.mpr ⟨hk,hj⟩,r⟩

theorem Config.drop_front (a : Config d (h+1) T B) : later h (front h S ∪ B)=B := by
  ext ⟨i,j⟩
  rw [mem_later,mem_union,mem_front]
  constructor
  · rintro ⟨h'|e,lt⟩
    · omega
    · exact e
  · intro e
    exact ⟨.inr e,a.above _ _ e⟩

theorem Config.size (a : Config d (h+1) T B) : (front h S ∪ B).card=S.card+B.card := by
  have dis : Disjoint (front h S) B := by
    apply disjoint_left.mpr
    rintro ⟨i,j⟩ hi e
    have := (mem_front.mp hi).2
    have := a.above _ _ e
    omega
  rw [card_union_of_disjoint dis,card_front]

theorem Config.card_split (a : Config d h S A) : A.card=S.card+(later h A).card := by
  rw [← a.rest.size (S:=S),a.split]

end HalfAnimals
