import Avoidance
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
A403164. Increasing cycles are specified by their descents: every descent
lands at the least element of its cycle. The avoidance condition bounds
the possible cycles and fixes the relative order of two 3-cycles.
-/
namespace IncCycles

variable {α : Type*} [LinearOrder α]

def Increasing (σ : Equiv.Perm α) : Prop :=
  ∀ i, σ i < i → ∀ j, σ.SameCycle i j → σ i ≤ j

variable {σ : Equiv.Perm α}

private theorem drop_triangle (ha : Avoids σ) (hi : Increasing σ) {i : α}
    (hd : σ i < i) (hnt : σ (σ i) ≠ i) : Triangle σ (σ i) (σ (σ i)) i := by
  have same : σ.SameCycle i i := Equiv.Perm.SameCycle.rfl
  have h₁ : σ i < σ (σ i) :=
    lt_of_le_of_ne (hi i hd _ same.apply_right.apply_right) (σ.injective.ne hd.ne')
  have h₂ : σ (σ i) < σ (σ (σ i)) := by
    apply lt_of_not_ge
    intro h
    have h' := lt_of_le_of_ne h (σ.injective.ne h₁.ne')
    have hle := hi _ h' (σ i) same.apply_left.apply_left.apply_right
    have hge := hi i hd _ same.apply_right.apply_right.apply_right
    exact hnt (σ.injective (le_antisymm hle hge))
  have h₃ : σ (σ (σ (σ i))) < σ (σ (σ i)) :=
    lt_of_le_of_ne (le_of_not_gt fun h => ha _ _ _ h₁ h₂ h₂ h) (σ.injective.ne h₂.ne')
  have hle := hi _ h₃ (σ i) same.apply_left.apply_left.apply_left.apply_right
  have hge := hi i hd _ same.apply_right.apply_right.apply_right.apply_right
  have eq := σ.injective (le_antisymm hle hge)
  exact ⟨h₁, lt_of_lt_of_eq h₂ eq, rfl, eq, rfl⟩

/-- A point belongs to an involutive orbit or to one increasing 3-cycle. -/
theorem cycle_cases (ha : Avoids σ) (hi : Increasing σ) (i : α) :
    σ (σ i) = i ∨ ∃ a b c, Triangle σ a b c ∧ (i = a ∨ i = b ∨ i = c) := by
  by_cases h : σ (σ i) = i
  · exact .inl h
  right
  have ne : σ i ≠ i := fun e => h (by rw [e,e])
  rcases lt_or_gt_of_ne ne with hd | hu
  · exact ⟨_,_,_,drop_triangle ha hi hd h, .inr (.inr rfl)⟩
  rcases lt_or_gt_of_ne (σ.injective.ne ne) with hd | hu'
  · have t := drop_triangle ha hi hd (σ.injective.ne h)
    exact ⟨_,_,_,t,.inr (.inl (σ.injective t.second).symm)⟩
  have hd : σ (σ (σ i)) < σ (σ i) :=
    lt_of_le_of_ne (le_of_not_gt fun e => ha _ _ _ hu hu' hu' e)
      (σ.injective.ne hu'.ne')
  have t := drop_triangle ha hi hd (σ.injective.ne (σ.injective.ne h))
  exact ⟨_,_,_,t,.inl (σ.injective (σ.injective t.second)).symm⟩

theorem two_order (ha : Avoids σ) {a b c d e f : α} (s : Triangle σ a b c)
    (t : Triangle σ d e f) (had : a < d) :
    a < d ∧ d < e ∧ e < b ∧ b < c ∧ c < f := by
  have heb : e < b := by
    apply lt_of_le_of_ne
    · apply le_of_not_gt
      intro h
      exact ha a d e had t.ab (by rw [s.first,t.first]; exact h)
        (by rw [t.first,t.second]; exact t.bc)
    · rw [← s.first, ← t.first]
      exact σ.injective.ne had.ne'
  have hcf : c < f := by
    apply lt_of_le_of_ne
    · apply le_of_not_gt
      intro h
      exact ha d e b t.ab heb (by rw [t.first,t.second]; exact t.bc)
        (by rw [t.second,s.second]; exact h)
    · rw [← s.second, ← t.second]
      exact σ.injective.ne heb.ne'
  exact ⟨had,t.ab,heb,s.bc,hcf⟩

theorem no_three (ha : Avoids σ) {a b c d e f g h i : α}
    (s : Triangle σ a b c) (t : Triangle σ d e f) (u : Triangle σ g h i)
    (had : a < d) (hdg : d < g) : False := by
  have hcf := (two_order ha s t had).2.2.2.2
  have hfi := (two_order ha t u hdg).2.2.2.2
  exact ha c f i hcf hfi (by rw [s.last,t.last]; exact had) (by rw [t.last,u.last]; exact hdg)

/-- One minimum per increasing 3-cycle. -/
def starts [Fintype α] (σ : Equiv.Perm α) : Finset α :=
  Finset.univ.filter (fun i => i < σ i ∧ σ i < σ (σ i) ∧ σ (σ (σ i)) = i)

theorem mem_starts [Fintype α] {i : α} :
    i ∈ starts σ ↔ Triangle σ i (σ i) (σ (σ i)) := by
  simp only [starts, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => ⟨h.1,h.2.1,rfl,rfl,h.2.2⟩, fun h => ⟨h.ab,h.bc,h.last⟩⟩

theorem at_most_two [Fintype α] (ha : Avoids σ) : (starts σ).card ≤ 2 := by
  apply Nat.le_of_not_lt
  rw [Finset.two_lt_card_iff]
  rintro ⟨a,b,c,ha',hb',hc',hab,hac,hbc⟩
  have s := mem_starts.mp ha'
  have t := mem_starts.mp hb'
  have u := mem_starts.mp hc'
  rcases lt_or_gt_of_ne hab with ab | ba
  · rcases lt_or_gt_of_ne hbc with bc | cb
    · exact no_three ha s t u ab bc
    rcases lt_or_gt_of_ne hac with ac | ca
    · exact no_three ha s u t ac cb
    · exact no_three ha u s t ca ab
  · rcases lt_or_gt_of_ne hac with ac | ca
    · exact no_three ha t s u ba ac
    rcases lt_or_gt_of_ne hbc with bc | cb
    · exact no_three ha t u s bc ca
    · exact no_three ha u t s cb ba

end IncCycles
