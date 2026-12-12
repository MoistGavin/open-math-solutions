import InvolutionCount

/-! Relate the descent test used in the proof to the definition in the
OEIS entry, for cycles of arbitrary length. -/
namespace IncCycles
variable {α : Type*} [LinearOrder α] [Fintype α] {σ : Equiv.Perm α}

/-- Starting with its least element, read the cycle up to its return.
All positions strictly before the return occur in increasing order. -/
def IncreasingCycles (σ : Equiv.Perm α) : Prop :=
  ∀ x, (∀ y, σ.SameCycle x y → x ≤ y) →
    ∃ k : ℕ, 0 < k ∧ (σ^k) x = x ∧
      ∀ i j : ℕ, i < j → j < k → (σ^i) x < (σ^j) x

private theorem read_cycle (hi : Increasing σ) : IncreasingCycles σ := by
  intro x hx
  have self : σ.SameCycle x x := Equiv.Perm.SameCycle.rfl
  have h : ∃ k : ℕ, (σ^(k+1)) x = x := by
    obtain ⟨m,hm⟩ := self.apply_left.exists_nat_pow_eq
    exact ⟨m,by rw [pow_succ,Equiv.Perm.mul_apply]; exact hm⟩
  let k := Nat.find h
  have step (i : ℕ) (hlt : i < k) : (σ^i) x < (σ^(i+1)) x := by
    have ne : (σ^i) x ≠ (σ^(i+1)) x := by
      rw [pow_succ,Equiv.Perm.mul_apply]
      apply (σ^i).injective.ne
      intro e
      exact Nat.find_min h (m := 0) (by unfold k at hlt; omega) (by simpa using e.symm)
    apply lt_of_le_of_ne _ ne
    apply le_of_not_gt
    intro hd
    apply Nat.find_min h hlt
    rw [pow_succ',Equiv.Perm.mul_apply] at hd ⊢
    exact le_antisymm (hi _ hd x self.pow_right.symm)
      (hx _ self.pow_right.apply_right)
  refine ⟨k+1,Nat.succ_pos _,Nat.find_spec h,?_⟩
  intro i j hij hj
  induction j with
  | zero => omega
  | succ j ih =>
    have s := step j (by omega)
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hij) with he|he
    · exact lt_trans (ih he (by omega)) s
    · rw [he]; exact s

omit [LinearOrder α] in
private theorem reach {x y : α} (h : σ.SameCycle x y)
    {k : ℕ} (hk : 0 < k) (hret : (σ^k) x = x) :
    ∃ i, i < k ∧ (σ^i) x = y := by
  obtain ⟨j,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction j with
  | zero => exact ⟨0,hk,rfl⟩
  | succ j ih =>
    obtain ⟨i,hi,he⟩ := ih
    rw [pow_succ',Equiv.Perm.mul_apply,← he,← Equiv.Perm.mul_apply,← pow_succ']
    rcases Nat.lt_or_eq_of_le hi with hlt|eq
    · exact ⟨i+1,hlt,rfl⟩
    · exact ⟨0,hk,by rw [show i+1=k from eq,hret]; rfl⟩

theorem increasing_iff : Increasing σ ↔ IncreasingCycles σ := by
  refine ⟨read_cycle,?_⟩
  intro hc y hd z hz
  classical
  let s := Finset.univ.filter (σ.SameCycle y)
  have h : s.Nonempty := ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Equiv.Perm.SameCycle.rfl⟩⟩
  obtain ⟨x,hx,hm⟩ := s.exists_min_image id h
  have ex := (Finset.mem_filter.mp hx).2
  have least : ∀ w, σ.SameCycle x w → x ≤ w := fun w hw =>
    hm w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ex.trans hw⟩)
  obtain ⟨k,hk,ret,up⟩ := hc x least
  obtain ⟨i,hi,he⟩ := reach ex.symm hk ret
  have step : (σ^(i+1)) x = σ y := by rw [pow_succ',Equiv.Perm.mul_apply,he]
  rcases Nat.lt_or_eq_of_le hi with hlt|eq
  · have bad := up i (i+1) (Nat.lt_succ_self i) hlt
    rw [he,step] at bad
    exact False.elim (hd.not_gt bad)
  · rw [← step,show i+1=k from eq,ret]
    exact least _ (ex.symm.trans hz)

open scoped Classical

noncomputable def oeisCount (n : ℕ) :=
  Fintype.card {σ : Equiv.Perm (Fin n) // Avoids σ ∧ IncreasingCycles σ}

theorem oeisCount_eq (n : ℕ) : oeisCount n = total n := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun _ => and_congr_right fun _ => increasing_iff.symm)

end IncCycles
