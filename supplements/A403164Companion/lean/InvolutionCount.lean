import BallotCount
import CycleStructure

/-! The subclass of A403164 with zero increasing 3-cycles. -/
namespace IncCycles
variable {α : Type*} [LinearOrder α] {σ : Equiv.Perm α}

theorem involutive_increasing [Finite α] (h : Function.Involutive σ) : Increasing σ := by
  intro i hd j hj
  obtain ⟨m,rfl⟩ := hj.exists_nat_pow_eq
  clear hj
  have e : (σ^m) i = i ∨ (σ^m) i = σ i := by
    induction m with
    | zero => exact .inl rfl
    | succ m ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with hm|hm
      · exact .inr (congrArg σ hm)
      · exact .inl ((congrArg σ hm).trans (h i))
  rcases e with he|he
  · rw [he]; exact hd.le
  · exact he.ge

theorem no_starts_iff [Fintype α] (ha : Avoids σ) :
    Increasing σ ∧ starts σ = ∅ ↔ Function.Involutive σ := by
  constructor
  · rintro ⟨hi,he⟩ i
    rcases cycle_cases ha hi i with h|⟨a,b,c,t,_⟩
    · exact h
    have hm : a ∈ starts σ := mem_starts.mpr (by rw [t.first,t.second]; exact t)
    rw [he] at hm
    exact False.elim (Finset.notMem_empty _ hm)
  · intro h
    refine ⟨involutive_increasing h,Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
    intro i hi
    have t := mem_starts.mp hi
    have bad := lt_trans t.ab t.bc
    exact bad.ne (h i).symm

open scoped Classical

noncomputable def classCount (n j : ℕ) : ℕ :=
  Fintype.card {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Increasing σ ∧ (starts σ).card = j}

theorem class_zero (n : ℕ) : classCount n 0 = n.choose (n/2) := by
  rw [classCount,← Ballot.involution_count]
  apply Fintype.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro σ
  change Avoids σ ∧ Increasing σ ∧ (starts σ).card = 0 ↔ Avoids σ ∧ Function.Involutive σ
  rw [Finset.card_eq_zero]
  exact and_congr_right fun ha => no_starts_iff ha

theorem class_large (n j : ℕ) (h : 2 < j) : classCount n j = 0 := by
  unfold classCount
  apply Fintype.card_eq_zero_iff.mpr
  exact ⟨fun s => h.not_ge (s.property.2.2 ▸ at_most_two s.property.1)⟩

noncomputable def total (n : ℕ) :=
  Fintype.card {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Increasing σ}

theorem class_sum (n : ℕ) :
    total n = classCount n 0 + classCount n 1 + classCount n 2 := by
  let s := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Avoids σ ∧ Increasing σ)
  have ht : total n = s.card := by
    rw [total,Fintype.card_subtype]
  have hc (j : ℕ) : classCount n j = (s.filter fun σ => (starts σ).card = j).card := by
    rw [classCount,Fintype.card_subtype]
    simp only [s,Finset.filter_filter,and_assoc]
  have hm : Set.MapsTo (fun σ : Equiv.Perm (Fin n) => (starts σ).card)
      (↑s : Set (Equiv.Perm (Fin n))) (↑(Finset.range 3) : Set ℕ) := by
    intro σ h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (at_most_two (Finset.mem_filter.mp h).2.1))
  rw [ht,Finset.card_eq_sum_card_fiberwise hm,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_one,hc,hc,hc]
end IncCycles
