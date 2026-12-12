import MirrorRows

namespace Mirror

variable {r a b : ℕ} [NeZero r] {s : ZMod r}

noncomputable def rowSum (s : ZMod r) (a : ℕ) : ℤ := by
  letI := Fintype.ofFinite (FixedRow s a)
  exact ∑ x : FixedRow s a, rowWeight x.val s

theorem no_fixed_odd (h : fixedCount s = 0) (ha : a % 2 = 1) :
    IsEmpty (FixedRow s a) := by
  refine ⟨fun x => ?_⟩
  have hle := odd_le_fixed s x.val.len
  have hp := parity s x.val x.property
  omega

theorem no_fixed_card (h : fixedCount s = 0) (ha : 0 < a) :
    Nat.card (FixedRow s (2*a)) = comp a (r/2) := by
  have hu (x : FixedRow s (2*a)) : oddCount s x.val.len = 0 * fixedCount s := by
    have hle := odd_le_fixed s x.val.len
    omega
  let e : Sector s (2*a) 0 ≃ FixedRow s (2*a) := Equiv.subtypeUnivEquiv hu
  have hr := reps_card s
  rw [← Nat.card_congr e, sector_card (by decide) (by omega) ha,
    show Fintype.card (Reps s) = r/2 by omega]

theorem no_fixed_sum (a : ℕ) (h : fixedCount s = 0) : rowSum s a = 0 := by
  unfold rowSum
  apply Finset.sum_eq_zero
  intro x _
  rw [rowWeight_eq]
  have hle := odd_le_fixed s x.val.len
  omega

theorem one_fixed_card (h : fixedCount s = 1) (ha : 0 < a) :
    Nat.card (FixedRow s a) = comp ((a+1)/2) ((r+1)/2) := by
  have hu (x : FixedRow s a) : oddCount s x.val.len = a%2 * fixedCount s := by
    have hle := odd_le_fixed s x.val.len
    have hp := parity s x.val x.property
    rw [h, mul_one]
    omega
  let e : Sector s a (a%2) ≃ FixedRow s a := Equiv.subtypeUnivEquiv hu
  have hr := reps_card s
  have hm : a + a%2 * fixedCount s = 2*((a+1)/2) := by rw [h, mul_one]; omega
  rw [← Nat.card_congr e, sector_card (by omega) hm (by omega),
    show Fintype.card (Reps s) = (r+1)/2 by omega]

theorem one_fixed_score (h : fixedCount s = 1) (x : FixedRow s a) :
    rowWeight x.val s = score a := by
  rw [rowWeight_eq, score]
  have hle := odd_le_fixed s x.val.len
  have hp := parity s x.val x.property
  split <;> omega

/-- For two fixed indices and even weight, both fixed entries are odd
or both are even. The signs split exactly along these two families. -/
def splitTwo (a : ℕ) (h : fixedCount s = 2) :
    Sector s (2*a) 1 ⊕ Sector s (2*a) 0 ≃ FixedRow s (2*a) := by
  let p := fun x : FixedRow s (2*a) => oddCount s x.val.len = 1 * fixedCount s
  have he (x : FixedRow s (2*a)) :
      oddCount s x.val.len = 0 * fixedCount s ↔ ¬p x := by
    have hle := odd_le_fixed s x.val.len
    have hp := parity s x.val x.property
    unfold p
    omega
  exact (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight he)).trans (Equiv.sumCompl p)

theorem two_fixed_sum (h : fixedCount s = 2) (ha : 0 < a) :
    rowSum s (2*a) = 2 * (comp a (r/2) : ℤ) := by
  let := Fintype.ofFinite (FixedRow s (2*a))
  let := Fintype.ofFinite (Sector s (2*a) 1)
  let := Fintype.ofFinite (Sector s (2*a) 0)
  have hc := reps_card s
  have hr := NeZero.pos r
  have hf : Fintype.card (Reps s) = r/2 + 1 := by omega
  have h1 : Nat.card (Sector s (2*a) 1) = comp (a+1) (r/2+1) := by
    rw [sector_card (by decide) (by omega) (Nat.succ_pos a), hf]
  have h0 : Nat.card (Sector s (2*a) 0) = comp a (r/2+1) := by
    rw [sector_card (by decide) (by omega) ha, hf]
  have hpos (x : Sector s (2*a) 1) :
      rowWeight ((splitTwo a h) (Sum.inl x)).val s = 2 := by
    change rowWeight x.val.val s = 2
    rw [rowWeight_eq]
    have hp := x.property
    omega
  have hneg (x : Sector s (2*a) 0) :
      rowWeight ((splitTwo a h) (Sum.inr x)).val s = -2 := by
    change rowWeight x.val.val s = -2
    rw [rowWeight_eq]
    have hp := x.property
    omega
  change (∑ x : FixedRow s (2*a), rowWeight x.val s) = _
  rw [← (splitTwo a h).sum_comp (fun x => rowWeight x.val s), Fintype.sum_sum_type]
  rw [Nat.card_eq_fintype_card] at h1 h0
  simp only [hpos, hneg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1, h0,
    comp_pascal ha (show 0 < r/2 by omega), Nat.cast_add]
  ring

end Mirror
