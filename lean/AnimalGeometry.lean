/-
Translate a row to its doubled distances d*h - 2*i from the wall.
For odd d the edges become steps of odd absolute size at most d.
-/
import AnimalEnumeration

set_option autoImplicit false
namespace HalfAnimals
open Finset

def Adj (d x y : ℕ) := x%2 ≠ y%2 ∧ x ≤ y+d ∧ y ≤ x+d

instance (d x y : ℕ) : Decidable (Adj d x y) := by
  unfold Adj
  infer_instance

def nbr (d : ℕ) (S : Row) : Row :=
  S.biUnion fun x => (range (x+d+1)).filter (Adj d x)

def Free (d : ℕ) (I : Row) := ∀ x ∈ I, ∀ y ∈ I, ¬Adj d x y

def position (d h i : ℕ) := d*h-2*i
def positions (d h : ℕ) (S : Row) := S.image (position d h)

variable {d x y h i : ℕ} {S T I : Row}

theorem Adj.symm (a : Adj d x y) : Adj d y x := ⟨Ne.symm a.1,a.2.2,a.2.1⟩

@[simp] theorem mem_nbr : y ∈ nbr d S ↔ ∃ x ∈ S, Adj d x y := by
  simp only [nbr,mem_biUnion,mem_filter,mem_range]
  exact exists_congr fun x => and_congr_right fun _ =>
    ⟨And.right,fun a => ⟨Nat.lt_succ_iff.mpr a.2.2,a⟩⟩

@[simp] theorem mem_nbr_singleton : y ∈ nbr d {x} ↔ Adj d x y := by simp

theorem nbr_mono (sub : S ⊆ T) : nbr d S ⊆ nbr d T := by
  intro i hi
  obtain ⟨k,hk,e⟩ := mem_nbr.mp hi
  exact mem_nbr.mpr ⟨k,sub hk,e⟩

theorem Free.disjoint (h : Free d I) (sub : S ⊆ I) : Disjoint I (nbr d S) := by
  apply disjoint_left.mpr
  intro y hy e
  obtain ⟨x,hx,a⟩ := mem_nbr.mp e
  exact h x (sub hx) y hy a

theorem free_insert : Free d (insert x I) ↔ Free d I ∧ Disjoint I (nbr d {x}) := by
  constructor
  · intro f
    refine ⟨fun _ ha _ hb => f _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb),?_⟩
    exact disjoint_left.mpr fun y hy e =>
      f x (mem_insert_self _ _) y (mem_insert_of_mem hy) (mem_nbr_singleton.mp e)
  · rintro ⟨f,dis⟩ a ha b hb e
    rcases mem_insert.mp ha with rfl|ha' <;> rcases mem_insert.mp hb with rfl|hb'
    · exact e.1 rfl
    · exact disjoint_left.mp dis hb' (mem_nbr_singleton.mpr e)
    · exact disjoint_left.mp dis ha' (mem_nbr_singleton.mpr e.symm)
    · exact f _ ha' _ hb' e

theorem position_inj (fit : Fits d h S) : Set.InjOn (position d h) ↑S := by
  intro i hi j hj e
  have := fit i hi
  have := fit j hj
  unfold position at e
  omega

theorem card_positions (fit : Fits d h S) : (positions d h S).card=S.card :=
  card_image_iff.mpr (position_inj fit)

theorem positions_free (fit : Fits d h S) : Free d (positions d h S) := by
  intro a ha b hb e
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  have := fit i hi
  have := fit j hj
  unfold Adj position at e
  omega

theorem positions_children (odd : d%2=1) (fit : Fits d h S) :
    positions d (h+1) (children d h S) = nbr d (positions d h S) := by
  ext y
  rw [mem_nbr]
  constructor
  · intro e
    obtain ⟨j,hj,rfl⟩ := mem_image.mp e
    obtain ⟨bound,i,hi,lo,up⟩ := mem_children.mp hj
    refine ⟨position d h i,mem_image_of_mem _ hi,?_⟩
    have := fit i hi
    unfold Adj position
    rw [Nat.mul_succ] at bound ⊢
    omega
  · rintro ⟨x,hx,e⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := fit i hi
    unfold Adj position at e
    refine mem_image.mpr ⟨(d*h+d-y)/2,mem_children.mpr ⟨?_,i,hi,?_,?_⟩,?_⟩
    all_goals
      try simp only [position,Nat.mul_succ]
      omega

theorem positions_inj (fit : Fits d h S) :
    Set.InjOn (positions d h) ↑S.powerset := by
  intro T ht U hu e
  have subT := mem_powerset.mp ht
  have subU := mem_powerset.mp hu
  ext i
  constructor
  · intro hi
    have hj := mem_image_of_mem (position d h) hi
    change position d h i ∈ positions d h T at hj
    rw [e] at hj
    obtain ⟨j,hj,eq⟩ := mem_image.mp hj
    exact position_inj fit (subU hj) (subT hi) eq ▸ hj
  · intro hi
    have hj := mem_image_of_mem (position d h) hi
    change position d h i ∈ positions d h U at hj
    rw [← e] at hj
    obtain ⟨j,hj,eq⟩ := mem_image.mp hj
    exact position_inj fit (subT hj) (subU hi) eq ▸ hj

theorem sum_children {α : Type} [AddCommMonoid α] (odd : d%2=1) (fit : Fits d h S)
    (f : Row → α) :
    ∑ T ∈ (children d h S).powerset, f (positions d (h+1) T) =
      ∑ U ∈ (nbr d (positions d h S)).powerset, f U := by
  rw [← positions_children odd fit,positions,powerset_image]
  exact (sum_image (f:=f) (positions_inj (fits_children (Subset.refl _)))).symm

end HalfAnimals
