import Mathlib.Data.Sigma.Order
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! A sorted assignment of prescribed row lengths exists and is unique,
even when some of the lengths are zero. -/
namespace IncCycles.Placement
open Finset

variable {ι α : Type*} [LinearOrder ι] [Fintype α]

def stripe (r : α → ι) (i : ι) := univ.filter (fun x => r x = i)

@[simp] theorem mem_stripe {r : α → ι} {i : ι} {x : α} :
    x ∈ stripe r i ↔ r x = i := by simp [stripe]

variable [Fintype ι]

theorem row_sum (r : α → ι) : ∑ i, (stripe r i).card = Fintype.card α := by
  unfold stripe
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem ordered_rows (m : ι → ℕ) {n : ℕ} (hn : ∑ i, m i = n) :
    ∃ r : Fin n → ι, Monotone r ∧ ∀ i, (stripe r i).card = m i := by
  have eq : Fintype.card (Σₗ i, Fin (m i)) = n := by
    rw [Fintype.card_lex,Fintype.card_sigma]
    simpa only [Fintype.card_fin] using hn
  let e := monoEquivOfFin _ eq
  let r := fun x => (e x).1
  refine ⟨r,?_,?_⟩
  · intro x y h
    rcases Sigma.Lex.le_def.mp (e.monotone h) with a|⟨a,_⟩
    · exact a.le
    · exact a.le
  · intro i
    let f : {x // r x = i} ≃ Fin (m i) :=
      (Equiv.subtypeEquiv (e.toEquiv.trans ofLex)
        (p := fun x => r x = i) (q := fun y => y.1 = i) (fun _ => Iff.rfl)).trans
          (Equiv.sigmaSubtype i)
    rw [stripe,← Fintype.card_subtype,Fintype.card_congr f,Fintype.card_fin]

variable [LinearOrder α]

private theorem row_ge {r s : α → ι} (hr : Monotone r) (hs : Monotone s)
    (h : ∀ i, (stripe r i).card = (stripe s i).card) (x : α) : s x ≤ r x := by
  apply le_of_not_gt
  intro hx
  let t := univ.filter (fun i => i ≤ r x)
  have eq := sum_congr (s₁ := t) rfl (fun i _ => h i)
  unfold stripe at eq
  rw [sum_card_fiberwise_eq_card_filter,sum_card_fiberwise_eq_card_filter] at eq
  have sub : (univ.filter fun y => s y ∈ t) ⊂ (univ.filter fun y => r y ∈ t) := by
    simp only [t,ssubset_def,Finset.subset_iff,mem_filter,mem_univ,true_and]
    constructor
    · intro y hy
      exact hr (le_of_not_gt fun hxy => hx.not_ge ((hs hxy.le).trans hy))
    · exact fun he => hx.not_ge (he (show r x ≤ r x from le_rfl))
  exact (card_lt_card sub).ne eq.symm

theorem unique_rows {r s : α → ι} (hr : Monotone r) (hs : Monotone s)
    (h : ∀ i, (stripe r i).card = (stripe s i).card) : r = s :=
  funext fun x => le_antisymm (row_ge hs hr (fun i => (h i).symm) x) (row_ge hr hs h x)

end IncCycles.Placement
