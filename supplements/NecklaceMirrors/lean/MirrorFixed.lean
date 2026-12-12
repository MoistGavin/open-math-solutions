import MirrorWeight
import MirrorBase

/-! The reflection i ↦ s−i on a row of runs. The shorter circular coordinate
is chosen from each pair, with exactly one representative for each singleton. -/

namespace Mirror

variable {r a b : ℕ} [NeZero r]

def fixedCount (s : ZMod r) : ℕ := ∑ i : ZMod r, if s = i+i then 1 else 0

private theorem count_twice (r t : ℕ) [NeZero r] (ht : t < 2*r) :
    (∑ i : ZMod r, if t = i.val+i.val then (1:ℕ) else 0) =
      if t % 2 = 0 then 1 else 0 := by
  split
  · next he =>
      have hv : (↑(t/2) : ZMod r).val = t/2 := ZMod.val_natCast_of_lt (by omega)
      rw [Finset.sum_eq_single_of_mem (↑(t/2) : ZMod r) (Finset.mem_univ _)]
      · rw [hv, if_pos (by omega)]
      · intro i _ hne
        apply if_neg
        intro h
        exact hne (ZMod.val_injective r (by omega))
  · next ho =>
      apply Finset.sum_eq_zero
      intro i _
      exact if_neg (by omega)

theorem fixed_formula (s : ZMod r) :
    fixedCount s = (if s.val % 2 = 0 then 1 else 0) +
      (if (s.val+r) % 2 = 0 then 1 else 0) := by
  have hs := s.val_lt
  rw [← count_twice r s.val (by omega), ← count_twice r (s.val+r) (by omega),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := i.val_lt
  have h : s = i+i ↔ s.val = (i.val+i.val) % r := by
    rw [← ZMod.val_add]
    exact (ZMod.val_injective r).eq_iff.symm
  rw [if_congr h rfl rfl]
  by_cases hlt : i.val+i.val < r
  · rw [Nat.mod_eq_of_lt hlt]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt hlt), Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

theorem fixed_odd (s : ZMod r) (hr : r % 2 = 1) : fixedCount s = 1 := by
  rw [fixed_formula]
  split_ifs <;> omega

theorem fixed_even (s : ZMod r) (hr : r % 2 = 0) :
    fixedCount s = if s.val % 2 = 0 then 2 else 0 := by
  rw [fixed_formula]
  split_ifs <;> omega

theorem fixed_pair (s : ZMod r) : fixedCount s + fixedCount (s-1) = 2 := by
  rcases Nat.mod_two_eq_zero_or_one r with he | ho
  · have hr : 1 < r := by
      have hp := NeZero.pos r
      omega
    have h1 : (1 : ZMod r).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr]
    have hs : s.val = ((s-1).val+1) % r := by
      have h := ZMod.val_add (s-1) 1
      rw [sub_add_cancel, h1] at h
      exact h
    have hv := (s-1).val_lt
    rw [fixed_even _ he, fixed_even _ he]
    by_cases hlt : (s-1).val + 1 < r
    · rw [Nat.mod_eq_of_lt hlt] at hs
      split_ifs <;> omega
    · rw [show (s-1).val + 1 = r by omega, Nat.mod_self] at hs
      split_ifs <;> omega
  · rw [fixed_odd _ ho, fixed_odd _ ho]

/-- Representatives from orbits of the involution. -/
abbrev Reps (s : ZMod r) := {i : ZMod r // i.val ≤ (s-i).val}

def rep (s i : ZMod r) : Reps s :=
  if h : i.val ≤ (s-i).val then ⟨i,h⟩
  else ⟨s-i, by rw [sub_sub_cancel]; omega⟩

omit [NeZero r] in
theorem rep_self {s : ZMod r} (i : Reps s) : rep s i.val = i := by
  unfold rep
  rw [dif_pos i.property]

omit [NeZero r] in
theorem fixed_iff (s i : ZMod r) : s = i+i ↔ s-i = i :=
  sub_eq_iff_eq_add.symm

theorem rep_symm (s i : ZMod r) : rep s (s-i) = rep s i := by
  have hv (j : ZMod r) : (rep s j).val = if j.val ≤ (s-j).val then j else s-j := by
    unfold rep
    split <;> rfl
  apply Subtype.ext
  rw [hv, hv, sub_sub_cancel]
  split_ifs
  · exact ZMod.val_injective r (by omega)
  · rfl
  · rfl
  · omega

omit [NeZero r] in
theorem rep_fixed {s i : ZMod r} (h : s = i+i) : (rep s i).val = i := by
  have he := (fixed_iff s i).mp h
  unfold rep
  split
  · rfl
  · exact he

theorem reps_sum (s : ZMod r) (v : ZMod r → ℕ) (hs : ∀ i, v (s-i) = v i) :
    2 * (∑ i : Reps s, v i.val) =
      (∑ i, v i) + (∑ i, if s = i+i then v i else 0) := by
  let f := fun i : ZMod r => if i.val ≤ (s-i).val then v i else 0
  have he : (∑ i : Reps s, v i.val) = ∑ i, f i := by
    unfold f
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp) v).symm
  rw [he, two_mul]
  conv_lhs => rhs; rw [← (Equiv.subLeft s).sum_comp f]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change f i + f (s-i) = _
  unfold f
  rw [sub_sub_cancel, hs, if_congr (fixed_iff s i) rfl rfl]
  by_cases h : s-i = i
  · simp [h]
  · have hne : (s-i).val ≠ i.val := fun hv => h (ZMod.val_injective r hv)
    split_ifs <;> omega

theorem reps_card (s : ZMod r) : 2 * Fintype.card (Reps s) = r + fixedCount s := by
  have h := reps_sum s (fun _ => 1) (fun _ => rfl)
  simpa [fixedCount, ZMod.card] using h

end Mirror
