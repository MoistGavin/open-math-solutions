import ReverseSets

/-!
Admissible upper sets of involutions avoiding 123. Positions are numbered
from 0. In each initial k+1 slots, at most as many upper points may occur as
in the final k slots. This condition suffices by reversing both sets.
-/
namespace IncCycles
open Finset

variable {n : ℕ}
def first (s : Finset (Fin n)) (k : ℕ) := s.filter fun i => i.val < k
def last (s : Finset (Fin n)) (k : ℕ) := s.filter fun i => n ≤ i.val + k

@[simp] theorem mem_first {s : Finset (Fin n)} {i : Fin n} {k : ℕ} :
    i ∈ first s k ↔ i ∈ s ∧ i.val < k := mem_filter
@[simp] theorem mem_last {s : Finset (Fin n)} {i : Fin n} {k : ℕ} :
    i ∈ last s k ↔ i ∈ s ∧ n ≤ i.val+k := mem_filter

theorem card_first {k : ℕ} (hk : k ≤ n) :
    (first (univ : Finset (Fin n)) k).card = k := by
  refine (card_bij (t := range k) (fun i _ => i.val) ?_ ?_ ?_).trans (card_range k)
  · exact fun _ h => mem_range.mpr (mem_first.mp h).2
  · exact fun _ _ _ _ h => Fin.ext h
  · intro i hi
    rw [mem_range] at hi
    exact ⟨⟨i,by omega⟩,mem_first.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem first_last (s : Finset (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (first s (n-k)).card + (last s k).card = s.card := by
  rw [first,last,show s.filter (fun i : Fin n => n ≤ i.val+k) =
      s.filter (fun i => ¬i.val < n-k) from filter_congr (fun i _ => by omega)]
  exact card_filter_add_card_filter_not _

theorem card_last {k : ℕ} (hk : k ≤ n) :
    (last (univ : Finset (Fin n)) k).card = k := by
  have h := first_last univ hk
  rw [card_first (Nat.sub_le _ _),card_fin] at h
  omega

theorem first_compl (s : Finset (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (first s k).card + (first sᶜ k).card = k := by
  have h := card_filter_add_card_filter_not (s := first (univ : Finset (Fin n)) k)
    (fun i => i ∈ s)
  rw [card_first hk] at h
  convert h using 3 <;> ext i <;> simp [and_comm]

theorem last_compl (s : Finset (Fin n)) {k : ℕ} (hk : k ≤ n) :
    (last s k).card + (last sᶜ k).card = k := by
  have h := card_filter_add_card_filter_not (s := last (univ : Finset (Fin n)) k)
    (fun i => i ∈ s)
  rw [card_last hk] at h
  convert h using 3 <;> ext i <;> simp [and_comm]

def upper (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun i => n ≤ i.val + (σ i).val

@[simp] theorem mem_upper {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    i ∈ upper σ ↔ n ≤ i.val + (σ i).val := by simp [upper]

def Admissible (s : Finset (Fin n)) : Prop :=
  ∀ k, k < n → (first s (k+1)).card ≤ (last s k).card

variable {σ : Equiv.Perm (Fin n)} {s : Finset (Fin n)}

theorem ascent (h : Avoids σ) {i j : Fin n} (hi : i < j) (hv : σ i < σ j) :
    i ∉ upper σ ∧ j ∈ upper σ := by
  simp only [mem_upper]
  constructor
  · have hc : (first (univ : Finset (Fin n)) i.val).card ≤
        (last (univ : Finset (Fin n)) (n-1-(σ i).val)).card := by
      apply card_le_card_of_injOn σ _ σ.injective.injOn
      intro u hu
      obtain ⟨_,hl⟩ := mem_first.mp hu
      have hx : u < i := hl
      have hgt : σ i < σ u := lt_of_le_of_ne
        (le_of_not_gt fun e => h _ _ _ hx hi e hv) (σ.injective.ne hx.ne')
      exact mem_last.mpr ⟨mem_univ _,by omega⟩
    rw [card_first (by omega),card_last (by omega)] at hc
    omega
  · have hc : (last (univ : Finset (Fin n)) (n-1-j.val)).card ≤
        ((first univ (σ j).val).erase (σ i)).card := by
      apply card_le_card_of_injOn σ _ σ.injective.injOn
      intro u hu
      obtain ⟨_,hl⟩ := mem_last.mp hu
      have hx : j < u := by omega
      have hlt : σ u < σ j := lt_of_le_of_ne
        (le_of_not_gt fun e => h _ _ _ hi hx hv e) (σ.injective.ne hx.ne')
      exact mem_erase.mpr ⟨σ.injective.ne (lt_trans hi hx).ne',
        mem_first.mpr ⟨mem_univ _,hlt⟩⟩
    have ht := card_erase_lt_of_mem (s := first univ (σ j).val) (a := σ i)
      (mem_first.mpr ⟨mem_univ _,hv⟩)
    rw [card_last (by omega)] at hc
    rw [card_first (by omega)] at ht
    omega

theorem upper_maps (h : Function.Involutive σ) (i : Fin n) :
    σ i ∈ upper σ ↔ i ∈ upper σ := by
  rw [mem_upper, h i,mem_upper,Nat.add_comm]

theorem upper_admissible (h : Function.Involutive σ) : Admissible (upper σ) := by
  intro k _
  apply card_le_card_of_injOn σ _ σ.injective.injOn
  intro i hi
  obtain ⟨hm,hl⟩ := mem_first.mp hi
  have := mem_upper.mp hm
  exact mem_last.mpr ⟨(upper_maps h i).mpr hm,by omega⟩

theorem assemble_upper (ha : Avoids σ) (h : Function.Involutive σ) :
    assemble (upper σ) = σ := by
  have down (x y : Fin n) (e : x ∈ upper σ ↔ y ∈ upper σ) (hxy : x < y) : σ y < σ x := by
    apply lt_of_le_of_ne _ (σ.injective.ne hxy.ne')
    exact le_of_not_gt fun k => (ascent ha hxy k).1 (e.mpr (ascent ha hxy k).2)
  apply Equiv.ext
  intro x
  change twoReversals (upper σ) x = σ x
  by_cases hx : x ∈ upper σ
  · rw [on_side hx]
    exact (reverseIn_unique σ (fun i => (upper_maps h i).mpr)
      (fun i a j b => down i j (iff_of_true a b)) x hx).symm
  · rw [off_side (mem_compl.mpr hx)]
    exact (reverseIn_unique σ
      (fun i a => mem_compl.mpr (mt (upper_maps h i).mp (mem_compl.mp a)))
      (fun i a j b => down i j (iff_of_false (mem_compl.mp a) (mem_compl.mp b)))
      x (mem_compl.mpr hx)).symm

private theorem first_grows {i : Fin n} (hi : i ∈ s) :
    (first s i.val).card < (first s (i.val+1)).card := by
  apply card_lt_card
  constructor
  · intro a ha
    rw [mem_first] at ha ⊢
    exact ⟨ha.1,by omega⟩
  · intro he
    have := mem_first.mp (he (mem_first.mpr ⟨hi,by omega⟩))
    omega

theorem upper_assemble (hs : Admissible s) : upper (assemble s) = s := by
  ext i
  rw [mem_upper]
  have hc := hs i.val i.isLt
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hi
    have hc' : (first sᶜ (i.val+1)).card ≤ (last sᶜ i.val).card := by
      apply card_le_card_of_injOn (assemble s) _ (assemble s).injective.injOn
      intro x hx
      obtain ⟨hm,hl⟩ := mem_first.mp hx
      have he := iff_of_false (mem_compl.mp hm) hi
      have hv : assemble s i ≤ assemble s x := by
        by_cases eq : i = x
        · rw [eq]
        · exact (assemble_anti (show x < i by omega) he).le
      exact mem_last.mpr ⟨mem_compl.mpr (mt (assemble_preserves s x).mp
        (mem_compl.mp hm)),by omega⟩
    have h₁ := first_compl s (k := i.val+1) (by omega)
    have h₂ := last_compl s (k := i.val) (by omega)
    omega
  · intro hi
    apply Nat.le_of_not_lt
    intro hh
    have hc' : (last s i.val).card ≤ (first s i.val).card := by
      apply card_le_card_of_injOn (assemble s) _ (assemble s).injective.injOn
      intro x hx
      obtain ⟨hm,hl⟩ := mem_last.mp hx
      have hlt : assemble s i < x := by omega
      have hv := assemble_anti hlt (iff_of_true ((assemble_preserves s i).mpr hi) hm)
      rw [assemble_invol] at hv
      exact mem_first.mpr ⟨(assemble_preserves s x).mpr hm,hv⟩
    have := first_grows hi
    omega

def involutionEquiv (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Function.Involutive σ} ≃
      {s : Finset (Fin n) // Admissible s} where
  toFun t := ⟨upper t.val, upper_admissible t.property.2⟩
  invFun s := ⟨assemble s.val, assemble_avoids s.val, assemble_invol s.val⟩
  left_inv t := Subtype.ext (assemble_upper t.property.1 t.property.2)
  right_inv s := Subtype.ext (upper_assemble s.property)

end IncCycles
