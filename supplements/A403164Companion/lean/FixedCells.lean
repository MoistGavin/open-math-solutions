import LocalCount
import TriangleLaw

/-! Fixed points of the three classes. A decreasing bijection on any
finite ordered set fixes its middle element precisely at odd cardinality. -/
namespace IncCycles.Stats
open Finset Placement

variable {α : Type*} [LinearOrder α] {σ : Equiv.Perm α}

def fixedIn (σ : Equiv.Perm α) (s : Finset α) :=
  (s.filter fun x => σ x = x).card

def fixed [Fintype α] (σ : Equiv.Perm α) := fixedIn σ univ

theorem fin_rev_fix (n : ℕ) :
    (univ.filter fun x : Fin n => x.rev = x).card = n%2 := by
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · rw [h,card_eq_zero,eq_empty_iff_forall_notMem]
    intro x hx
    have e := congrArg Fin.val (mem_filter.mp hx).2
    rw [Fin.val_rev] at e
    omega
  · rw [h,card_eq_one]
    refine ⟨⟨n/2,by omega⟩,Finset.ext fun i => ?_⟩
    simp only [mem_filter,mem_univ,true_and,mem_singleton,Fin.ext_iff,Fin.val_rev]
    omega

theorem fixed_rev (s : Finset α) (stable : ∀ x ∈ s, σ x ∈ s)
    (anti : ∀ x ∈ s, ∀ y ∈ s, x < y → σ y < σ x) :
    fixedIn σ s = s.card%2 := by
  let e := s.orderIsoOfFin rfl
  have eσ (i : Fin s.card) : σ (e i).val = (e i.rev).val := by
    rw [reverseIn_unique σ stable anti _ (e i).property]
    change (e (e.symm (e i)).rev).val = _
    rw [e.symm_apply_apply]
  rw [← fin_rev_fix]
  symm
  refine card_bij (fun i _ => (e i).val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨(e i).property,by rw [eσ,(mem_filter.mp hi).2]⟩
  · exact fun _ _ _ _ h => e.injective (Subtype.ext h)
  · intro x hx
    obtain ⟨hs,he⟩ := mem_filter.mp hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hs⟩
    have hv : (e i).val = x := congrArg Subtype.val hi
    refine ⟨i,mem_filter.mpr ⟨mem_univ _,e.injective (Subtype.ext ?_)⟩,hv⟩
    rw [← eσ,hv,he]

theorem fixed_parts [Fintype α] {s t : Finset α} (dis : Disjoint s t)
    (all : ∀ x, σ x = x → x ∈ s ∨ x ∈ t) :
    fixed σ = fixedIn σ s + fixedIn σ t := by
  unfold fixed fixedIn
  rw [← card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _)),
    ← filter_union]
  apply congrArg Finset.card
  ext x
  simp only [mem_filter,mem_univ,true_and,mem_union]
  exact ⟨fun h => ⟨all _ h,h⟩,And.right⟩

theorem fixed_assemble {n : ℕ} (s : Finset (Fin n)) :
    fixed (assemble s) = s.card%2 + (n-s.card)%2 := by
  rw [fixed_parts (s := s) (t := sᶜ) disjoint_compl_right
    (fun x _ => or_iff_not_imp_left.mpr mem_compl.mpr)]
  rw [fixed_rev s (fun x => (assemble_preserves s x).mpr)
    (fun x hx y hy h => assemble_anti h (iff_of_true hx hy))]
  rw [fixed_rev sᶜ (fun x hx => mem_compl.mpr (mt (assemble_preserves s x).mp (mem_compl.mp hx)))
    (fun x hx y hy h => assemble_anti h (iff_of_false (mem_compl.mp hx) (mem_compl.mp hy))),
    card_compl,Fintype.card_fin]

variable [Fintype α] {d : Bool} {l : α → Role}

private theorem fixed_diag (f : Local l σ) (u : Role)
    (h : ∀ v, edge u v → v = u) (hw : band u ≠ .W) (hv : band u ≠ .V) :
    fixedIn σ (univ.filter fun x => l x = u) = occ l u%2 := by
  apply fixed_rev
  · intro x hx
    have he := f.links.step x
    rw [(mem_filter.mp hx).2] at he
    exact mem_filter.mpr ⟨mem_univ _,h _ he⟩
  · intro x hx y hy hxy
    let a : Fiber l (band u) := ⟨x,congrArg band (mem_filter.mp hx).2⟩
    let b : Fiber l (band u) := ⟨y,congrArg band (mem_filter.mp hy).2⟩
    exact f.down _ hw hv (show a < b from hxy)

theorem fixed_layout (h : Matches d σ l) :
    fixed σ = (extract l).h%2 + (extract l).k%2 := by
  have f := necessary h.1 h.2.1 h.2.2
  rw [fixed_parts (s := univ.filter fun x => l x = .H)
    (t := univ.filter fun x => l x = .K),
    fixed_diag f .H (by decide) (by decide) (by decide),
    fixed_diag f .K (by decide) (by decide) (by decide)]
  · rfl
  · exact disjoint_left.mpr fun _ hx hy =>
      (by have he := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2; contradiction)
  · intro x hx
    have he := f.links.step x
    rw [hx] at he
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ u, edge u u → u = .H ∨ u = .K by decide) _ he

end IncCycles.Stats
