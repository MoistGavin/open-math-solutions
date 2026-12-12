import SecondDiff

/-! A constant-memory recurrence for the total and all three subclasses. -/
namespace IncCycles.Rates

theorem even_step (m : ℕ) (hm : 0 < m) :
    2 * diff oeisCount (2*m) = (5*(m:ℤ)-1) * catalan m ∧
    diff f₁ (2*m) = ((m:ℤ)-1) * catalan m ∧
    2 * diff f₂ (2*m) = ((m:ℤ)-1) * catalan m := by
  have hu := all_diff (2*m) (by omega)
  have hv := one_diff (2*m) (by omega)
  have hw := two_diff (2*m) (by omega)
  rw [show 2*m+3=2*(m+1)+1 by omega,oddB,show 2*m+2=2*(m+1) by omega,
    evenB,oddB,evenB,next_bin,bin_cat m] at hu
  rw [show 2*m+2=2*(m+1) by omega,evenB,oddB,evenB,next_bin,bin_cat m] at hv
  rw [show 2*m+2=2*(m+1) by omega,evenB,evenB,next_bin,bin_cat m] at hw
  exact ⟨by linarith only [hu],by linarith only [hv],by linarith only [hw]⟩

theorem odd_step (m : ℕ) :
    diff oeisCount (2*m+1) = ((m:ℤ)+1)*catalan (m+1) ∧
    2 * diff f₁ (2*m+1) = bin (m+1) ∧ diff f₂ (2*m+1) = 0 := by
  have hu := all_diff (2*m+1) (by omega)
  have hv := one_diff (2*m+1) (by omega)
  have hw := two_diff (2*m+1) (by omega)
  rw [show 2*m+1+3=2*(m+1+1) by omega,evenB,show 2*m+1+2=2*(m+1)+1 by omega,
    oddB,show 2*m+1+1=2*(m+1) by omega,evenB,oddB,next_bin (m+1),bin_cat (m+1),
    Nat.cast_add,Nat.cast_one] at hu
  rw [show 2*m+1+2=2*(m+1)+1 by omega,oddB,show 2*m+1+1=2*(m+1) by omega,
    evenB,oddB] at hv
  rw [show 2*m+1+2=2*(m+1)+1 by omega,oddB,oddB] at hw
  exact ⟨by linarith only [hu],by linarith only [hv],by linarith only [hw]⟩

theorem no_short {n j : ℕ} (hn : n < 3) (hj : j ≠ 0) : classCount n j = 0 := by
  classical
  unfold classCount
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun t => ?_⟩
  have h : starts t.val = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have s := mem_starts.mp hx
    have a := s.ab
    have b := s.bc
    omega
  exact hj (t.property.2.2.symm.trans (by rw [h]; rfl))

theorem initial :
    oeisCount 0 = 1 ∧ oeisCount 1 = 1 ∧ oeisCount 2 = 2 ∧
    (∀ n < 3, f₁ n = 0 ∧ f₂ n = 0) := by
  have h (n : ℕ) (hn : n < 3) : oeisCount n = n.choose (n/2) := by
    rw [oeisCount_eq,class_sum,class_zero,no_short hn (by decide : 1 ≠ 0),
      no_short hn (by decide : 2 ≠ 0)]
    simp
  refine ⟨h 0 (by decide),h 1 (by decide),h 2 (by decide),fun n hn =>
    ⟨no_short hn (by decide : 1 ≠ 0),no_short hn (by decide : 2 ≠ 0)⟩⟩

theorem cat_pos (n : ℕ) : 0 < (catalan n : ℤ) := by
  have e := Nat.centralBinom_pos n
  rw [← succ_mul_catalan_eq_centralBinom] at e
  exact_mod_cast Nat.pos_of_mul_pos_left e

theorem strictly_convex (n : ℕ) : 0 < diff oeisCount n := by
  by_cases hn : n = 0
  · subst n
    rw [diff,initial.1,initial.2.1,initial.2.2.1]
    decide
  rcases Nat.mod_two_eq_zero_or_one n with h|h
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m := ⟨n/2,by omega⟩
    have e := (even_step m (by omega)).1
    have p := mul_pos (show 0 < 5*(m:ℤ)-1 by omega) (cat_pos m)
    omega
  · obtain ⟨m,rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2,by omega⟩
    rw [(odd_step m).1]
    exact mul_pos (by omega) (cat_pos _)

end IncCycles.Rates
