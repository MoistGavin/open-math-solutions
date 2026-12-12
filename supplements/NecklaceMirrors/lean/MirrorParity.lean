import MirrorFixed

/-! Parity of the lengths of fixed runs determines whether a reflection
passes through beads or gaps. This section also covers odd total length. -/

namespace Mirror

variable {r a b : ℕ} [NeZero r]

def oddCount (s : ZMod r) (v : ZMod r → ℕ) : ℕ :=
  ∑ i, if s = i+i then v i % 2 else 0

def half (s : ZMod r) (v : ZMod r → ℕ) (i : ZMod r) : ℕ :=
  if s = i+i then (v i + 1) / 2 else v i

omit [NeZero r] in
theorem fixed_symm (s i : ZMod r) : s = (s-i)+(s-i) ↔ s = i+i := by
  rw [fixed_iff, sub_sub_cancel, fixed_iff, eq_comm]

theorem half_sum (s : ZMod r) (v : ZMod r → ℕ) (hs : ∀ i, v (s-i) = v i) :
    2 * (∑ i : Reps s, half s v i.val) = (∑ i, v i) + oddCount s v := by
  have he : ∀ i, half s v (s-i) = half s v i := by
    intro i
    simp only [half, fixed_symm, hs]
  rw [reps_sum s _ he, oddCount, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold half
  split_ifs <;> omega

theorem odd_le_fixed (s : ZMod r) (v : ZMod r → ℕ) : oddCount s v ≤ fixedCount s := by
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> omega

theorem uniform_even {s : ZMod r} {v : ZMod r → ℕ} (h : oddCount s v = 0)
    (i : ZMod r) (hi : s = i+i) : v i % 2 = 0 := by
  unfold oddCount at h
  simpa only [if_pos hi] using (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)

theorem uniform_odd {s : ZMod r} {v : ZMod r → ℕ} (h : oddCount s v = fixedCount s)
    (i : ZMod r) (hi : s = i+i) : v i % 2 = 1 := by
  have he : ∀ j ∈ (Finset.univ : Finset (ZMod r)),
      (if s = j+j then v j % 2 else 0) ≤ (if s = j+j then 1 else 0) := by
    intro j _
    split <;> omega
  simpa only [if_pos hi] using (Finset.sum_eq_sum_iff_of_le he).mp h i (Finset.mem_univ _)

theorem parity (s : ZMod r) (x : Run.Row (ZMod r) a) (hs : ∀ i, x.len (s-i) = x.len i) :
    oddCount s x.len % 2 = a % 2 := by
  have h := half_sum s x.len hs
  rw [x.total] at h
  omega

theorem rowWeight_eq (x : Run.Row (ZMod r) a) (s : ZMod r) :
    rowWeight x s = 2 * (oddCount s x.len : ℤ) - ↑(fixedCount s) := by
  unfold oddCount fixedCount
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold score
  split_ifs <;> omega

theorem weight_eq (p : Run.Runs r a b) (s : ZMod r) : weight p s =
    2 * ((oddCount s p.1.len : ℤ) + ↑(oddCount (s-1) p.2.len)) - 2 := by
  unfold weight
  rw [rowWeight_eq, rowWeight_eq]
  have h := fixed_pair s
  omega

theorem weight_even {p : Run.Runs r a b} {s : ZMod r} (hp : Run.Reflect p s)
    (h : a % 2 = b % 2) : weight p s = 2 ∨ weight p s = -2 := by
  have ha := parity s p.1 (fun i => (hp i).1)
  have hb := parity (s-1) p.2 (fun i => (hp i).2)
  have hm := odd_le_fixed s p.1.len
  have hn := odd_le_fixed (s-1) p.2.len
  have ht := fixed_pair s
  rw [weight_eq]
  omega

theorem weight_odd {p : Run.Runs r a b} {s : ZMod r} (hp : Run.Reflect p s)
    (h : a % 2 ≠ b % 2) : weight p s = 0 := by
  have ha := parity s p.1 (fun i => (hp i).1)
  have hb := parity (s-1) p.2 (fun i => (hp i).2)
  have hm := odd_le_fixed s p.1.len
  have hn := odd_le_fixed (s-1) p.2.len
  have ht := fixed_pair s
  rw [weight_eq]
  omega

end Mirror
