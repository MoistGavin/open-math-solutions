import Slots
import Mathlib.Data.Fintype.Powerset

/-! A layout of prescribed shape is equivalent to one independently
chosen subset in each row of the grid. -/
namespace IncCycles.Placement
open Finset

def Arranged (d : Bool) (a : Shape) {n : ℕ} (l : Fin n → Role) :=
  Monotone (level d l) ∧ Sized d a l

abbrev Selector (d : Bool) (a : Shape) {n : ℕ} (r : Fin n → Fin 13) :=
  ∀ i, ↥((stripe r i).powersetCard (slot d a i true))

variable {n : ℕ} {d : Bool} {a : Shape} {l : Fin n → Role} {r : Fin n → Fin 13}

theorem Arranged.rows_eq (o : Arranged d a l) (hr : Monotone r)
    (hw : ∀ i, (stripe r i).card = length d a i) : rows d l = r := by
  have hm : Monotone (rows d l) := fun _ _ h => o.1 h
  exact unique_rows hm hr fun i => (o.2.length i).trans (hw i).symm

def select (hr : Monotone r) (hw : ∀ i, (stripe r i).card = length d a i)
    (w : {l : Fin n → Role // Arranged d a l}) : Selector d a r := fun i => by
  refine ⟨marked d w.val i true,mem_powersetCard.mpr ⟨?_,w.property.2.marked i true⟩⟩
  rw [← w.property.rows_eq hr hw]
  exact filter_subset _ _

theorem select_injective (hr : Monotone r) (hw : ∀ i, (stripe r i).card = length d a i) :
    Function.Injective (select hr hw) := by
  intro u v h
  have eq := (u.property.rows_eq hr hw).trans (v.property.rows_eq hr hw).symm
  apply Subtype.ext
  funext x
  have he : row d (u.val x) = row d (v.val x) := congrFun eq x
  apply code_inj d _ _ he
  have e : marked d u.val (row d (u.val x)) true = marked d v.val (row d (u.val x)) true :=
    congrArg Subtype.val (congrFun h _)
  have h' : x ∈ marked d u.val (row d (u.val x)) true ↔
      x ∈ marked d v.val (row d (u.val x)) true := by rw [e]
  simp only [mem_marked,he,eq_self,true_and] at h'
  exact Bool.eq_iff_iff.mpr h'

def bucket (s : Selector d a r) (i : Fin 13) (b : Bool) :=
  if b then (s i).val else stripe r i \ (s i).val

theorem bucket_size (hw : ∀ i, (stripe r i).card = length d a i)
    (s : Selector d a r) (i : Fin 13) (b : Bool) :
    (bucket s i b).card = slot d a i b := by
  obtain ⟨sub,eq⟩ := mem_powersetCard.mp (s i).property
  cases b
  · simp only [bucket,Bool.false_eq_true,if_false,card_sdiff_of_subset sub,hw,eq,length]
    omega
  · exact eq

def chosen (s : Selector d a r) (x : Fin n) : Bool := decide (x ∈ (s (r x)).val)

theorem bucket_mem (s : Selector d a r) (i : Fin 13) (b : Bool) (x : Fin n) :
    x ∈ bucket s i b ↔ r x = i ∧ chosen s x = b := by
  have sub := (mem_powersetCard.mp (s i).property).1
  by_cases he : r x = i
  · subst i; cases b <;> simp [bucket,chosen]
  · have hn : x ∉ (s i).val := fun h => he (mem_stripe.mp (sub h))
    cases b <;> simp [bucket,chosen,he,hn]

theorem select_surjective (hr : Monotone r) (hw : ∀ i, (stripe r i).card = length d a i) :
    Function.Surjective (select hr hw) := by
  intro s
  have avail (x : Fin n) : ∃ u, pick d (r x) (chosen s x) = some u := by
    have hpos : 0 < (bucket s (r x) (chosen s x)).card :=
      card_pos.mpr ⟨x,(bucket_mem _ _ _ _).mpr ⟨rfl,rfl⟩⟩
    rw [bucket_size hw,slot] at hpos
    cases h : pick d (r x) (chosen s x) with
    | some u => exact ⟨u,rfl⟩
    | none => rw [h] at hpos; exact False.elim (Nat.lt_irrefl 0 hpos)
  choose l hl using avail
  have keys (x : Fin n) := pick_ok _ _ _ _ (hl x)
  have mark (i : Fin 13) (b : Bool) : marked d l i b = bucket s i b := by
    ext x
    rw [mem_marked,bucket_mem,(keys x).1,(keys x).2]
  have ord : Arranged d a l := by
    constructor
    · intro x y hxy
      unfold level
      rw [(keys x).1,(keys y).1]
      exact hr hxy
    · intro u
      rw [← marked_occ d,mark,bucket_size hw,slot,pick_role]
      rfl
  refine ⟨⟨l,ord⟩,?_⟩
  funext i
  exact Subtype.ext (mark i true)

noncomputable def selectEquiv (hr : Monotone r) (hw : ∀ i, (stripe r i).card = length d a i) :
    {l : Fin n → Role // Arranged d a l} ≃ Selector d a r :=
  Equiv.ofBijective (select hr hw) ⟨select_injective hr hw,select_surjective hr hw⟩

open scoped Classical

theorem arranged_count (n : ℕ) (d : Bool) (a : Shape) :
    Fintype.card {l : Fin n → Role // Arranged d a l} =
      if (∑ i, length d a i) = n then choices d a else 0 := by
  split
  next h =>
    obtain ⟨r,hr,hw⟩ := ordered_rows _ h
    rw [Fintype.card_congr (selectEquiv hr hw),Fintype.card_pi,choices]
    refine prod_congr rfl fun i _ => ?_
    rw [Fintype.card_coe,card_powersetCard,hw]
  next h =>
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun w => h (w.property.2.total.trans (Fintype.card_fin _))⟩

end IncCycles.Placement
