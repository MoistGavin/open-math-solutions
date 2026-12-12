/-
Removing the leftmost vacant site leaves a shorter interval.
-/
import AnimalInterval

set_option autoImplicit false
noncomputable section
namespace HalfAnimals
open Finset PowerSeries
open scoped Classical

theorem succ_free (d : ℕ) (I : Row) :
    Free d (I.image Nat.succ) ↔ Free d I := by
  have eq (x y : ℕ) : Adj d x.succ y.succ ↔ Adj d x y := by
    unfold Adj
    omega
  constructor
  · intro h x hx y hy e
    exact h _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) ((eq x y).mpr e)
  · intro h x hx y hy e
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h a ha b hb ((eq _ _).mp e)

theorem shift (d : ℕ) (V : Row) :
    part d (V.image Nat.succ) ∅ {0} = part d V ∅ ∅ := by
  unfold part
  rw [powerset_image,sum_image ((image_injective Nat.succ_injective).injOn)]
  apply sum_congr rfl
  intro I _
  simp [atom,weight,succ_free,card_image_of_injective _ Nat.succ_injective]

theorem left_empty (d n : ℕ) :
    part d (range (n+1)) ∅ {0} = U * Z d n := by
  have h : range (n+1) = insert 0 ((range n).image Nat.succ) := by
    ext i
    cases i <;> simp
  have no : 0 ∉ (range n).image Nat.succ := by simp
  rw [h,part_insert _ _ _ no]
  simp only [notMem_empty,if_false,mem_singleton,if_true,add_zero,shift]
  rfl

theorem boundary (d n : ℕ) :
    Z d (n+1) + signed d (range (n+1)) {0} = U * Z d n := by
  rw [← left_empty,show ({0} : Row)=insert 0 ∅ by rfl,part_vacant]
  simp [signed,Z,sub_eq_add_neg]

end HalfAnimals
