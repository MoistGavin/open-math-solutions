/-
Finite enumeration by removing exactly the first layer.
Each next layer is an arbitrary subset of the available children.
-/
import AnimalSites
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false
namespace HalfAnimals
open Finset

def children (d h : ℕ) (S : Row) : Row :=
  (range (d*(h+1)+1)).filter (fun j => 2*j ≤ d*(h+1) ∧ ∃ i ∈ S, i ≤ j ∧ j ≤ i+d)

variable {d h n i : ℕ} {S T : Row} {A B : Sites}

theorem mem_children :
    i ∈ children d h S ↔ 2*i ≤ d*(h+1) ∧ ∃ j ∈ S, j ≤ i ∧ i ≤ j+d := by
  rw [children,mem_filter,mem_range]
  exact ⟨And.right,fun e => ⟨by omega,e⟩⟩

theorem fits_children (ht : T ⊆ children d h S) : Fits d (h+1) T :=
  fun _ e => (mem_children.mp (ht e)).1

theorem Config.child_subset (a : Config d h S A) :
    layer (h+1) A ⊆ children d h S := by
  intro i hi
  have e := mem_layer.mp hi
  obtain ⟨k,hk,r⟩ := a.parent i h le_rfl e
  exact mem_children.mpr ⟨a.half _ _ e,k,(a.first k).mp hk,r⟩

theorem Config.prepend (a : Config d (h+1) T B) (fit : Fits d h S)
    (ht : T ⊆ children d h S) : Config d h S (front h S ∪ B) := by
  constructor
  · intro i j e
    rcases mem_union.mp e with u|u
    · exact (mem_front.mp u).2.ge
    · exact le_trans (Nat.le_succ h) (a.above _ _ u)
  · intro i j e
    rcases mem_union.mp e with u|u
    · obtain ⟨hi,rfl⟩ := mem_front.mp u
      exact fit _ hi
    · exact a.half _ _ u
  · intro i
    rw [mem_union,mem_front]
    constructor
    · rintro (⟨e,_⟩|e)
      · exact e
      · have := a.above _ _ e
        omega
    · exact fun e => .inl ⟨e,rfl⟩
  · intro i j hj e
    have e' : (i,j+1) ∈ B := by
      rcases mem_union.mp e with u|u
      · have := (mem_front.mp u).2
        omega
      · exact u
    by_cases top : j=h
    · subst j
      obtain ⟨k,hk,r⟩ := (mem_children.mp (ht ((a.first i).mp e'))).2
      exact ⟨k,mem_union_left _ (mem_front.mpr ⟨hk,rfl⟩),r⟩
    · obtain ⟨k,hk,r⟩ := a.parent i j (by omega) e'
      exact ⟨k,mem_union_right _ hk,r⟩

def configurations (d h : ℕ) (S : Row) (n : ℕ) : Finset Sites :=
  if w : S.Nonempty ∧ S.card ≤ n then
    ((children d h S).powerset.biUnion fun T => configurations d (h+1) T (n-S.card)).image
      (fun B => front h S ∪ B)
  else if S=∅ ∧ n=0 then {∅} else ∅
termination_by n
decreasing_by
  have := card_pos.mpr w.1
  omega

theorem mem_configurations (fit : Fits d h S) :
    A ∈ configurations d h S n ↔ Config d h S A ∧ A.card=n := by
  induction n using Nat.strong_induction_on generalizing h S A with
  | h n ih =>
    rw [configurations]
    split
    · rename_i hs
      have less : n-S.card<n := by have := card_pos.mpr hs.1; omega
      rw [mem_image]
      constructor
      · rintro ⟨B,hb,rfl⟩
        obtain ⟨T,ht,e⟩ := mem_biUnion.mp hb
        have sub := mem_powerset.mp ht
        obtain ⟨cfg,sz⟩ := (ih _ less (fits_children sub)).mp e
        exact ⟨cfg.prepend fit sub,by rw [cfg.size]; omega⟩
      · rintro ⟨cfg,sz⟩
        refine ⟨later h A,mem_biUnion.mpr ⟨layer (h+1) A,mem_powerset.mpr cfg.child_subset,
          (ih _ less (fits_children cfg.child_subset)).mpr ⟨cfg.rest,?_⟩⟩,cfg.split⟩
        have := cfg.card_split
        omega
    · rename_i hs
      split
      · rename_i h0
        obtain ⟨rfl,rfl⟩ := h0
        rw [mem_singleton]
        exact ⟨fun e => by subst A; exact ⟨empty_config d h,rfl⟩,fun e => e.1.empty⟩
      · rename_i hn
        simp only [notMem_empty,false_iff]
        rintro ⟨cfg,sz⟩
        by_cases hS : S.Nonempty
        · exact hs ⟨hS,by have := cfg.card_split; omega⟩
        · have he := not_nonempty_iff_eq_empty.mp hS
          subst S
          exact hn ⟨rfl,by rw [cfg.empty,card_empty] at sz; exact sz.symm⟩

theorem count_eq (d n : ℕ) :
    count d n = (configurations d 0 {0} (n+1)).card := by
  have fit : Fits d 0 {0} := by simp [Fits]
  let s := {A : Sites | Animal d A ∧ A.card=n+1}
  have e : s = ↑(configurations d 0 {0} (n+1)) := by
    ext A
    exact (and_congr animal_iff Iff.rfl).trans (mem_configurations fit).symm
  change Nat.card (↥s) = _
  rw [e,Nat.card_eq_fintype_card]
  exact Fintype.card_coe _

theorem card_step (hs : S.Nonempty) (hn : S.card≤n) :
    (configurations d h S n).card =
    ∑ T ∈ (children d h S).powerset, (configurations d (h+1) T (n-S.card)).card := by
  rw [configurations,dif_pos ⟨hs,hn⟩]
  refine (card_image_iff.mpr ?_).trans (card_biUnion ?_)
  · intro A ha B hb e
    obtain ⟨T,ht,ea⟩ := mem_biUnion.mp ha
    obtain ⟨U,hu,eb⟩ := mem_biUnion.mp hb
    have ca := ((mem_configurations (fits_children (mem_powerset.mp ht))).mp ea).1
    have cb := ((mem_configurations (fits_children (mem_powerset.mp hu))).mp eb).1
    exact (ca.drop_front (S:=S)).symm.trans ((congrArg (later h) e).trans cb.drop_front)
  · intro T ht U hu ne
    apply disjoint_left.mpr
    intro A ea eb
    have ca := ((mem_configurations (fits_children (mem_powerset.mp ht))).mp ea).1
    have cb := ((mem_configurations (fits_children (mem_powerset.mp hu))).mp eb).1
    exact ne (ca.layer_eq.symm.trans cb.layer_eq)

end HalfAnimals
