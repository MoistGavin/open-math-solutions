import MirrorHalving
import MirrorGrowth

namespace Mirror

variable {c : Counts}

theorem one_mirror_odd (laws : Laws c) {a b : ℕ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    c.L a b 1 = 1 := by
  have ha' : 1 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  let x : Ray := ⟨a, b, 1, by decide, ha', hb', by simp⟩
  have h := laws.oddFold x 1 rfl (ha.trans hb.symm)
  simpa [x, Ray.eval, foldedOdd, tuples, comp] using h.1

theorem epsilon_lower (a b r : ℕ) : -1 ≤ epsilon a b r := by
  unfold epsilon
  split <;> omega

theorem lower_bound (laws : Laws c) {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (r - 1) * c.M a b r + c.gap (2*a) (2*b) (2*r) ≤ c.bead (2*a) (2*b) (2*r) := by
  have hh := halving laws hr ha hb
  have hl := laws.subset a b r hr ha hb
  have he := mul_le_mul_of_nonneg_right (epsilon_lower a b r)
    (Nat.cast_nonneg (α := ℤ) (c.L a b r))
  have hc : (((r - 1) * c.M a b r : ℕ) : ℤ) =
      (r : ℤ) * c.M a b r - c.M a b r := by
    rw [Nat.cast_mul, Nat.cast_sub hr, Nat.cast_one, sub_mul, one_mul]
  omega

theorem dominance (laws : Laws c) {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    c.gap (2*a) (2*b) (2*r) ≤ c.bead (2*a) (2*b) (2*r) :=
  le_trans (Nat.le_add_left _ _) (lower_bound laws hr ha hb)

theorem tie_one_iff (laws : Laws c) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c.bead (2*a) (2*b) (2*1) = c.gap (2*a) (2*b) (2*1) ↔
      a % 2 = 1 ∧ b % 2 = 1 := by
  have h := halving laws (r := 1) (by decide) ha hb
  rw [one_run laws ha hb] at h
  constructor
  · intro he
    rw [he, sub_self] at h
    by_contra hnot
    have heps : 0 ≤ epsilon a b 1 := by
      unfold epsilon
      split <;> omega
    have hp := mul_nonneg heps (Nat.cast_nonneg (α := ℤ) (c.L a b 1))
    omega
  · rintro ⟨ho, ho'⟩
    rw [one_mirror_odd laws ho ho'] at h
    have heps : epsilon a b 1 = -1 := by simp [epsilon, ho, ho']
    rw [heps] at h
    omega

/-- The only ties are the alternating triples and the odd-odd one-run family
at half size. This includes the overlap at (1,1,1). -/
theorem tie_iff (laws : Laws c) {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    c.bead (2*a) (2*b) (2*r) = c.gap (2*a) (2*b) (2*r) ↔
      (a = r ∧ b = r) ∨ (r = 1 ∧ a % 2 = 1 ∧ b % 2 = 1) := by
  by_cases h : r = 1
  · subst r
    rw [tie_one_iff laws ha hb]
    omega
  have hr' : 1 < r := by omega
  constructor
  · intro he
    have hbnd := lower_bound laws hr ha hb
    have hz : (r - 1) * c.M a b r = 0 := by omega
    have h0 := (Nat.mul_eq_zero.mp hz).resolve_left (by omega)
    obtain ⟨e,f,_⟩ := (total_zero_iff laws hr ha hb).mp h0
    exact .inl ⟨e,f⟩
  · rintro (⟨ea, eb⟩ | ⟨h1,_⟩)
    · have h0 := (total_zero_iff laws hr ha hb).mpr ⟨ea, eb, hr'⟩
      have hle := laws.subset a b r hr ha hb
      have hl : c.L a b r = 0 := by omega
      have hh := halving laws hr ha hb
      rw [h0, hl, Nat.cast_zero, mul_zero, mul_zero] at hh
      omega
    · exact (h h1).elim

end Mirror
