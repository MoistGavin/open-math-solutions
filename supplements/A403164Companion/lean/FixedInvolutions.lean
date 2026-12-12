import FixedCells

/-! At even positive size the central bit of an admissible marking can
be toggled. This switches the two possible fixed-point counts. -/
namespace IncCycles.Stats
open Finset
open scoped Classical

abbrev Class (n j : ℕ) :=
  {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Increasing σ ∧ (starts σ).card = j}

noncomputable def joint (n j k : ℕ) :=
  Fintype.card {t : Class n j // fixed t.val = k}

theorem joint_sum (n j k : ℕ) :
    joint n j k = ∑ t : Class n j, if fixed t.val = k then 1 else 0 := by
  rw [joint,Fintype.card_subtype,sum_boole,Nat.cast_id]

theorem joint_bound (n j k : ℕ) : joint n j k ≤ classCount n j := by
  exact Fintype.card_le_of_injective (fun t : {t : Class n j // fixed t.val = k} =>
    (t.val : Class n j)) Subtype.val_injective

def markEquiv (n : ℕ) : Class n 0 ≃ {s : Finset (Fin n) // Admissible s} := by
  refine Equiv.trans ?_ (involutionEquiv n)
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro σ
  change Avoids σ ∧ Increasing σ ∧ (starts σ).card = 0 ↔ Avoids σ ∧ Function.Involutive σ
  rw [card_eq_zero]
  exact and_congr_right fun ha => no_starts_iff ha

variable {m n : ℕ}

def toggle (i : Fin n) (s : Finset (Fin n)) :=
  if i ∈ s then s.erase i else insert i s

theorem toggle_twice (i : Fin n) (s : Finset (Fin n)) :
    toggle i (toggle i s) = s := by
  by_cases h : i ∈ s
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h,erase_insert h]

theorem toggle_mem (s : Finset (Fin n)) {x i : Fin n} (h : x ≠ i) :
    x ∈ toggle i s ↔ x ∈ s := by
  unfold toggle
  split <;> simp [h]

theorem toggle_parity (i : Fin n) (s : Finset (Fin n)) :
    s.card%2 + (toggle i s).card%2 = 1 := by
  by_cases h : i ∈ s
  · rw [toggle,if_pos h,card_erase_of_mem h]
    have := card_pos.mpr ⟨i,h⟩
    omega
  · rw [toggle,if_neg h,card_insert_of_notMem h]
    omega

theorem toggle_admissible (i : Fin (2*m)) (hi : i.val = m)
    {s : Finset (Fin (2*m))} (hs : Admissible s) : Admissible (toggle i s) := by
  have small (k : ℕ) (hk : k < m) :
      (first (toggle i s) (k+1)).card ≤ (last (toggle i s) k).card := by
    have e : first (toggle i s) (k+1) = first s (k+1) := by
      ext x
      rw [mem_first,mem_first]
      by_cases h : x = i
      · subst x; simp [hi,show ¬m<k+1 by omega]
      · rw [toggle_mem s h]
    have f : last (toggle i s) k = last s k := by
      ext x
      rw [mem_last,mem_last]
      by_cases h : x = i
      · subst x; simp [hi,show ¬2*m ≤ m+k by omega]
      · rw [toggle_mem s h]
    rw [e,f]
    exact hs k (by omega)
  intro k hk
  by_cases h : k < m
  · exact small k h
  let j := 2*m-1-k
  have hj : j < m := by unfold j; omega
  have e := small j hj
  have f := first_last (toggle i s) hk.le
  have g := first_last (toggle i s) (show j ≤ 2*m by omega)
  rw [show 2*m-k=j+1 by unfold j; omega] at f
  rw [show 2*m-j=k+1 by unfold j; omega] at g
  omega

def switch (hm : 0 < m) : Equiv.Perm {s : Finset (Fin (2*m)) // Admissible s} := by
  let i : Fin (2*m) := ⟨m,by omega⟩
  let f := fun s : {s : Finset (Fin (2*m)) // Admissible s} =>
    (⟨toggle i s.val,toggle_admissible i rfl s.property⟩ :
      {s : Finset (Fin (2*m)) // Admissible s})
  have e : Function.Involutive f := fun s => Subtype.ext (toggle_twice i s.val)
  exact ⟨f,f,e,e⟩

theorem joint_zero_formula (n k : ℕ) :
    joint n 0 k = ∑ s : {s : Finset (Fin n) // Admissible s},
      if s.val.card%2+(n-s.val.card)%2 = k then 1 else 0 := by
  rw [joint_sum,← (markEquiv n).symm.sum_comp]
  refine sum_congr rfl fun s _ => ?_
  change (if fixed (assemble s.val) = k then 1 else 0) = _
  rw [fixed_assemble]

theorem zero_even_tie (hm : 0 < m) : joint (2*m) 0 0 = joint (2*m) 0 2 := by
  rw [joint_zero_formula,joint_zero_formula,← Equiv.sum_comp (switch hm)
    (fun s => if s.val.card%2+(2*m-s.val.card)%2 = 2 then (1:ℕ) else 0)]
  refine sum_congr rfl fun s _ => ?_
  let i : Fin (2*m) := ⟨m,by omega⟩
  have p : s.val.card%2+((switch hm) s).val.card%2 = 1 := toggle_parity i s.val
  have b := card_le_univ s.val
  have c := card_le_univ ((switch hm) s).val
  rw [Fintype.card_fin] at b c
  split_ifs <;> omega

theorem zero_even (hm : 0 < m) : 2 * joint (2*m) 0 0 = classCount (2*m) 0 := by
  rw [two_mul]
  conv_lhs => rhs; rw [zero_even_tie hm]
  rw [joint_zero_formula,joint_zero_formula,← sum_add_distrib]
  have e : classCount (2*m) 0 = ∑ _s : {s : Finset (Fin (2*m)) // Admissible s}, 1 := by
    rw [sum_const,smul_eq_mul,mul_one,card_univ]
    exact Fintype.card_congr (markEquiv _)
  rw [e]
  refine sum_congr rfl fun s _ => ?_
  have b := card_le_univ s.val
  rw [Fintype.card_fin] at b
  split_ifs <;> omega

theorem zero_odd (m : ℕ) : joint (2*m+1) 0 1 = classCount (2*m+1) 0 := by
  rw [joint_zero_formula]
  have e : classCount (2*m+1) 0 =
      ∑ _s : {s : Finset (Fin (2*m+1)) // Admissible s}, 1 := by
    rw [sum_const,smul_eq_mul,mul_one,card_univ]
    exact Fintype.card_congr (markEquiv _)
  rw [e]
  refine sum_congr rfl fun s _ => ?_
  have b := card_le_univ s.val
  rw [Fintype.card_fin] at b
  split_ifs <;> omega

end IncCycles.Stats
