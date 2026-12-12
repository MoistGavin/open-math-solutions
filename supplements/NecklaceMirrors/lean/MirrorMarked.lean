import MirrorRowCounts

/-! Counting reflection-marked run tuples. The first and second rows
are reflected about consecutive parameters s and s−1, respectively. -/

namespace Mirror

variable {r a b : ℕ} [NeZero r]

abbrev PairAt (a b : ℕ) (s : ZMod r) := FixedRow s a × FixedRow (s-1) b

def marks (r a b : ℕ) [NeZero r] : (Σ s : ZMod r, PairAt a b s) ≃ Run.Marked r a b where
  toFun u := ⟨((u.2.1.val,u.2.2.val),u.1), fun i => ⟨u.2.1.property i, u.2.2.property i⟩⟩
  invFun z := ⟨z.val.2, ⟨z.val.1.1, fun i => (z.property i).1⟩,
    ⟨z.val.1.2, fun i => (z.property i).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem marked_card (r a b : ℕ) [NeZero r] :
    Nat.card (Run.Marked r a b) = ∑ s : ZMod r, Nat.card (PairAt a b s) := by
  rw [← Nat.card_congr (marks r a b), Nat.card_sigma]

noncomputable local instance fixedFintype (s : ZMod r) (a : ℕ) :
    Fintype (FixedRow s a) := Fintype.ofFinite _

noncomputable def pairSum (a b : ℕ) (s : ZMod r) : ℤ :=
  ∑ u : PairAt a b s, weight (u.1.val, u.2.val) s

theorem marked_weight (r a b : ℕ) [NeZero r] [Fintype (Run.Marked r a b)] :
    (∑ z : Run.Marked r a b, weight z.val.1 z.val.2) = ∑ s : ZMod r, pairSum a b s := by
  rw [← (marks r a b).sum_comp (fun z => weight z.val.1 z.val.2), Fintype.sum_sigma]
  rfl

theorem pairSum_mul (a b : ℕ) (s : ZMod r) :
    pairSum a b s = (Nat.card (FixedRow (s-1) b) : ℤ) * rowSum s a +
      (Nat.card (FixedRow s a) : ℤ) * rowSum (s-1) b := by
  unfold pairSum
  rw [Fintype.sum_prod_type]
  simp only [weight, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Nat.card_eq_fintype_card, ← Finset.mul_sum]
  rfl

theorem pairSum_double (s : ZMod r) (hr : r % 2 = 0) (ha : 0 < a) (hb : 0 < b) :
    pairSum (2*a) (2*b) s = 2 * (tuples a b (r/2) : ℤ) := by
  rw [pairSum_mul, tuples, Nat.cast_mul]
  have ht := fixed_pair s
  have h := fixed_even s hr
  split at h
  · have h' : fixedCount (s-1) = 0 := by omega
    rw [two_fixed_sum h ha, no_fixed_sum _ h', no_fixed_card h' hb]
    ring
  · have h' : fixedCount (s-1) = 2 := by omega
    rw [two_fixed_sum h' hb, no_fixed_sum _ h, no_fixed_card h ha]
    ring

theorem double_weight (r a b : ℕ) [NeZero r] [Fintype (Run.Marked r (2*a) (2*b))]
    (hr : r % 2 = 0) (ha : 0 < a) (hb : 0 < b) :
    (∑ z : Run.Marked r (2*a) (2*b), weight z.val.1 z.val.2) =
      (r : ℤ) * (2 * (tuples a b (r/2) : ℤ)) := by
  rw [marked_weight]
  simp only [fun s : ZMod r => pairSum_double s hr ha hb, Finset.sum_const,
    Finset.card_univ, ZMod.card, nsmul_eq_mul]

theorem pairs_even_empty (s : ZMod r) (hr : r % 2 = 0)
    (ha : a % 2 = 1) (hb : b % 2 = 1) : IsEmpty (PairAt a b s) := by
  have ht := fixed_pair s
  have h := fixed_even s hr
  split at h
  · have h' : fixedCount (s-1) = 0 := by omega
    exact ⟨fun p => (no_fixed_odd h' hb).false p.2⟩
  · exact ⟨fun p => (no_fixed_odd h ha).false p.1⟩

/-- Off the all-even case, with even total length, at most one axis type
can occur. This hypothesis is automatic at odd scale on a normalized ray. -/
theorem odd_pair (s : ZMod r) (ha : 0 < a) (hb : 0 < b)
    (hab : a%2 = b%2) (h : r%2 = 1 ∨ a%2 = 1) :
    Nat.card (PairAt a b s) = foldedOdd a b r ∧
    pairSum a b s = 2 * score a * (foldedOdd a b r : ℤ) := by
  by_cases hr : r % 2 = 1
  · have h1 := fixed_odd s hr
    have h2 := fixed_odd (s-1) hr
    have hc : Nat.card (PairAt a b s) = foldedOdd a b r := by
      rw [Nat.card_prod, one_fixed_card h1 ha, one_fixed_card h2 hb, foldedOdd, if_pos hr]
      rfl
    refine ⟨hc, ?_⟩
    have hw (u : PairAt a b s) : weight (u.1.val, u.2.val) s = 2 * score a := by
      change rowWeight u.1.val s + rowWeight u.2.val (s-1) = 2 * score a
      rw [one_fixed_score h1 u.1, one_fixed_score h2 u.2, two_mul]
      simp only [score, hab]
    unfold pairSum
    simp only [hw, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      hc, mul_comm _ (2 * score a)]
  · have he := pairs_even_empty s (Nat.mod_two_ne_one.mp hr) (h.resolve_left hr)
      (hab.symm.trans (h.resolve_left hr))
    have hz := Nat.card_eq_zero.mpr (Or.inl he)
    rw [foldedOdd, if_neg hr, hz, pairSum, Fintype.sum_empty]
    simp

theorem odd_marked (r a b : ℕ) [NeZero r] [Fintype (Run.Marked r a b)]
    (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2) (h : r%2 = 1 ∨ a%2 = 1) :
    Nat.card (Run.Marked r a b) = r * foldedOdd a b r ∧
    (∑ z : Run.Marked r a b, weight z.val.1 z.val.2) =
      (r : ℤ) * (2 * score a * (foldedOdd a b r : ℤ)) := by
  rw [marked_card, marked_weight]
  simp only [fun s : ZMod r => (odd_pair s ha hb hab h).1,
    fun s : ZMod r => (odd_pair s ha hb hab h).2, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, Nat.cast_id, and_self]

end Mirror
