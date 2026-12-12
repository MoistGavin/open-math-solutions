import MirrorDivisors

namespace Mirror

variable {c : Counts}

theorem epsilon_mod (x : Ray) {k : ℕ} (hk : k % 2 = 1) :
    x.eval epsilon k = epsilon x.a x.b x.r := by
  simp only [Ray.eval, epsilon, odd_mul_mod hk]

theorem epsilon_even (x : Ray) {k : ℕ} (hk : k % 2 ≠ 1) :
    x.eval epsilon k = 0 := by
  have h : (k*x.r) % 2 ≠ 1 := by
    rw [Nat.mul_mod, Nat.mod_two_ne_one.mp hk]
    simp
  simp only [Ray.eval, epsilon, if_neg h]

theorem epsilon_mixed {a b : ℕ} (r : ℕ) (h : a % 2 ≠ b % 2) :
    epsilon a b r = 0 := by
  unfold epsilon
  split <;> omega

theorem folded_odd_sum (laws : Laws c) (x : Ray) (k : ℕ) (hk : k % 2 = 1) :
    (∑ d ∈ k.divisors, x.eval c.delta d) =
      ∑ d ∈ k.divisors, -(epsilon x.a x.b x.r) * Int.ofNat (x.eval c.L d) := by
  by_cases hab : x.a % 2 = x.b % 2
  · obtain ⟨hl, hd⟩ := laws.oddFold x k hk hab
    simp only [Int.ofNat_eq_natCast] at hd ⊢
    rw [← Finset.mul_sum, ← Nat.cast_sum, hd, hl]
    by_cases hr : x.r % 2 = 1
    · congr 1
      simp only [epsilon, if_pos hr, ← hab]
      split <;> omega
    · simp only [Ray.eval, foldedOdd, odd_mul_mod hk, if_neg hr, Nat.cast_zero, mul_zero]
  · refine Finset.sum_congr rfl fun d hd => ?_
    have ho := odd_closed d k (Nat.dvd_of_mem_divisors hd) hk
    simp only [Ray.eval, Counts.delta, odd_mul_mod ho, if_neg hab,
      epsilon_mixed x.r hab, neg_zero, zero_mul]

theorem odd_correction (laws : Laws c) (x : Ray) (k : ℕ) (hk : k % 2 = 1) :
    x.eval c.delta k = -(epsilon x.a x.b x.r) * Int.ofNat (x.eval c.L k) := by
  refine divisor_injective (x.eval c.delta)
    (fun d => -(epsilon x.a x.b x.r) * Int.ofNat (x.eval c.L d))
    (fun n => n % 2 = 1) odd_closed (fun n _ hn => folded_odd_sum laws x n hn)
    k (by omega) hk

theorem doubled_sum (laws : Laws c) (x : Ray) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ (2*k).divisors, x.eval c.delta d) =
      ∑ d ∈ k.divisors, Int.ofNat (x.eval c.rooted d) := by
  have hf := laws.doubleFold x k hk
  have hp := folded_difference (Nat.mul_pos hk x.pos)
    (Nat.mul_le_mul_left k x.le_a) (Nat.mul_le_mul_left k x.le_b)
  change 2 * _ = (↑(x.eval foldedBead k : ℕ) : ℤ) - ↑(x.eval foldedGap k : ℕ) at hf
  have hfix : (↑(x.eval foldedBead k : ℕ) : ℤ) - ↑(x.eval foldedGap k : ℕ) =
      2 * ↑(x.eval tuples k : ℕ) := hp
  rw [hfix] at hf
  simp only [Int.ofNat_eq_natCast]
  rw [← Nat.cast_sum, laws.root x k hk]
  omega

theorem halving_on_ray (laws : Laws c) (x : Ray) (k : ℕ) (hk : 0 < k) :
    x.eval c.delta (2*k) = Int.ofNat (x.eval c.rooted k) +
      x.eval epsilon k * Int.ofNat (x.eval c.L k) := by
  rw [halve_divisor_sums (x.eval c.delta) (fun d => Int.ofNat (x.eval c.rooted d))
    (doubled_sum laws x) k hk]
  split
  · next h =>
      rw [odd_correction laws x k h, epsilon_mod x h, neg_mul, sub_neg_eq_add]
  · next h => rw [epsilon_even x h, zero_mul, add_zero, sub_zero]

/-- At doubled parameters the excess of mirrors through beads is determined by
the two primitive counts at half size. -/
theorem halving (laws : Laws c) {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (c.bead (2*a) (2*b) (2*r) : ℤ) - c.gap (2*a) (2*b) (2*r) =
      (r : ℤ) * c.M a b r + epsilon a b r * c.L a b r := by
  obtain ⟨x, k, hk, rfl, rfl, rfl⟩ := normalize hr ha hb
  have hd := halving_on_ray laws x k hk
  simp only [Ray.eval, Counts.rooted, Counts.delta, Nat.mul_assoc, Nat.mul_mod_right,
    if_true, Int.ofNat_eq_natCast, Nat.cast_mul] at hd
  simpa only [Nat.cast_mul, mul_assoc] using hd

end Mirror
