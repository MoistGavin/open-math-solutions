import MirrorRun

/-!
# The total number of doubled reflective classes

The two choices of which color meets the axis yield a second halving law.
Along with the signed difference this determines both axis counts separately.
-/

namespace Mirror

variable {r a b : ℕ} [NeZero r] {s : ZMod r}

theorem two_fixed_card (h : fixedCount s = 2) (ha : 0 < a) :
    Nat.card (FixedRow s (2*a)) = comp a (r/2) + 2 * comp a (r/2+1) := by
  have hc := reps_card s
  have hr := NeZero.pos r
  have hf : Fintype.card (Reps s) = r/2 + 1 := by omega
  rw [← Nat.card_congr (splitTwo a h), Nat.card_sum,
    sector_card (by decide) (by omega) (Nat.succ_pos a),
    sector_card (by decide) (by omega) ha, hf, comp_pascal ha (by omega)]
  omega

theorem two_axis_total (s : ZMod r) (hr : r%2 = 0) (ha : 0 < a) (hb : 0 < b) :
    Nat.card (PairAt (2*a) (2*b) s) + Nat.card (PairAt (2*a) (2*b) (s-1)) =
      2 * (foldedGap a b (r/2) + tuples a b (r/2)) := by
  have hi := fixed_even s hr
  have hj := fixed_pair s
  have hk := fixed_pair (s-1)
  unfold PairAt
  rw [Nat.card_prod, Nat.card_prod, foldedGap, tuples]
  split at hi
  · have h1 : fixedCount (s-1) = 0 := by omega
    have h2 : fixedCount (s-1-1) = 2 := by omega
    rw [two_fixed_card hi ha, no_fixed_card h1 hb, no_fixed_card h1 ha, two_fixed_card h2 hb]
    ring
  · have h1 : fixedCount (s-1) = 2 := by omega
    have h2 : fixedCount (s-1-1) = 0 := by omega
    rw [no_fixed_card hi ha, two_fixed_card h1 hb, two_fixed_card h1 ha, no_fixed_card h2 hb]
    ring

theorem unsigned_count (r : ℕ) [NeZero r] (hr : r%2 = 0) (ha : 0 < a) (hb : 0 < b) :
    Nat.card (Run.Marked r (2*a) (2*b)) =
      r * (foldedGap a b (r/2) + tuples a b (r/2)) := by
  rw [marked_card]
  apply Nat.mul_left_cancel (show 0 < 2 by decide)
  rw [two_mul]
  conv_lhs => rhs; rw [← (Equiv.subRight 1).sum_comp (fun s => Nat.card (PairAt (2*a) (2*b) s))]
  rw [← Finset.sum_add_distrib]
  simp only [Equiv.subRight_apply]
  simp only [fun s : ZMod r => two_axis_total s hr ha hb, Finset.sum_const,
    Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

omit [NeZero r] in
theorem comp_ratio (hr : 0 < r) (ha : r ≤ a) :
    r * comp a (r+1) = (a-r) * comp a r := by
  have h := Nat.choose_succ_right_eq (a-1) (r-1)
  rw [Nat.sub_add_cancel hr, show a-1-(r-1) = a-r by omega] at h
  rw [comp, comp, Nat.add_sub_cancel, mul_comm r, mul_comm (a-r), h]

omit [NeZero r] in
theorem unsigned_ratio (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    r * (foldedGap a b r + tuples a b r) = (a+b-r) * tuples a b r := by
  unfold foldedGap tuples
  rw [mul_add, mul_add, ← mul_assoc r (comp a (r+1)), comp_ratio hr ha,
    mul_left_comm r (comp a r) (comp b (r+1)), comp_ratio hr hb,
    show a+b-r = (a-r)+(b-r)+r by omega]
  ring

theorem unsigned_partition (x : Ray) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ (2*k).divisors, x.eval Run.L d) = x.eval foldedGap k + x.eval tuples k := by
  let _ : NeZero x.r := ⟨x.pos.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  have hl := Run.marked_roots x.a x.b x.r (2*k) x.coprime
  rw [Nat.mul_assoc 2 k x.a, Nat.mul_assoc 2 k x.b,
    unsigned_count _ (by rw [Nat.mul_assoc]; omega)
      (Nat.mul_pos hk (x.pos.trans_le x.le_a)) (Nat.mul_pos hk (x.pos.trans_le x.le_b)),
    show 2*k*x.r/2 = k*x.r by rw [Nat.mul_assoc]; omega] at hl
  exact Nat.mul_left_cancel (NeZero.pos _) hl.symm

theorem unsigned_divisors (x : Ray) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ (2*k).divisors, Int.ofNat (x.eval Run.L d)) =
      ∑ d ∈ k.divisors, Int.ofNat (d*(x.a+x.b-x.r)*x.eval Run.M d) := by
  simp only [Int.ofNat_eq_natCast, ← Nat.cast_sum]
  rw [unsigned_partition x k hk]
  apply congrArg (fun n : ℕ => (n : ℤ))
  apply Nat.mul_left_cancel (Nat.mul_pos hk x.pos)
  have hp := unsigned_ratio (Nat.mul_pos hk x.pos) (Nat.mul_le_mul_left k x.le_a)
    (Nat.mul_le_mul_left k x.le_b)
  change k*x.r * (x.eval foldedGap k + x.eval tuples k) =
    (k*x.a+k*x.b-k*x.r) * x.eval tuples k at hp
  rw [hp, ← Mirror.runLaws.root x k hk, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  change (k*x.a+k*x.b-k*x.r) * (d*x.r * x.eval Run.M d) = _
  rw [← Nat.mul_add, ← Nat.mul_sub_left_distrib]
  ring

/-- The indicator for an odd common scale. -/
def correction (a b r : ℕ) : ℕ :=
  if a%2 = 0 ∧ b%2 = 0 ∧ r%2 = 0 then 0 else 1

theorem correction_on_ray (x : Ray) (k : ℕ) :
    x.eval correction k = if k%2 = 1 then 1 else 0 := by
  by_cases h : k%2 = 1
  · have hn : ¬(x.a%2 = 0 ∧ x.b%2 = 0 ∧ x.r%2 = 0) := by
      rintro ⟨ha,hb,hr⟩
      have h' := off_even x (ha.trans hb.symm)
      omega
    simp only [Ray.eval, correction, odd_mul_mod h, if_neg hn, if_pos h]
  · have he (t : ℕ) : (k*t)%2 = 0 := by
      rw [Nat.mul_mod, Nat.mod_two_ne_one.mp h, zero_mul, Nat.zero_mod]
    simp only [Ray.eval, correction, he, and_self, if_true, if_neg h]

end Mirror

namespace Run

variable {a b r : ℕ}

/-- A second halving law recovers the total number of reflective classes. -/
theorem unsigned_halving (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    L (2*a) (2*b) (2*r) + Mirror.correction a b r * L a b r = (a+b-r) * M a b r := by
  obtain ⟨x,k,hk,rfl,rfl,rfl⟩ := Mirror.normalize hr ha hb
  have h := Mirror.halve_divisor_sums
    (fun d => Int.ofNat (x.eval L d))
    (fun d => Int.ofNat (d*(x.a+x.b-x.r)*x.eval M d))
    (Mirror.unsigned_divisors x) k hk
  have hc := Mirror.correction_on_ray x k
  rw [← Nat.mul_add, ← Nat.mul_sub_left_distrib]
  unfold Mirror.Ray.eval at hc h
  rw [hc]
  simp only [Int.ofNat_eq_natCast, Nat.mul_assoc] at h
  rw [Nat.mul_assoc k]
  split <;> simp_all only [if_true, if_false, one_mul, zero_mul] <;> omega

/-- Individual numbers of bead-axis and gap-axis classes at doubled size. -/
theorem axis_formulas (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    2 * (bead (2*a) (2*b) (2*r) : ℤ) =
      ((a : ℤ) + b) * M a b r +
        (Mirror.epsilon a b r - Mirror.correction a b r) * L a b r ∧
    2 * (gap (2*a) (2*b) (2*r) : ℤ) =
      ((a : ℤ) + b - 2*r) * M a b r -
        (Mirror.epsilon a b r + Mirror.correction a b r) * L a b r := by
  have hd := halving hr ha hb
  have hu := congrArg (fun n : ℕ => (n : ℤ)) (unsigned_halving hr ha hb)
  rw [← bead_add_gap _ _ _ (by omega)] at hu
  have hs : r ≤ a+b := by omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hs] at hu
  constructor
  · linarith only [hd,hu]
  · linarith only [hd,hu]

theorem tie_one_counts (ha : a % 2 = 1) (hb : b % 2 = 1) :
    bead (2*a) (2*b) 2 = (a+b-2)/2 ∧ gap (2*a) (2*b) 2 = (a+b-2)/2 := by
  have ha' : 1 ≤ a := by omega
  have hb' : 1 ≤ b := by omega
  have hz := Mirror.one_run Mirror.runLaws ha' hb'
  change M a b 1 = 1 at hz
  have hl := Mirror.one_mirror_odd Mirror.runLaws ha hb
  change L a b 1 = 1 at hl
  have ht := unsigned_halving (r := 1) (by decide) ha' hb'
  have he := (tie_iff (r := 1) (by decide) ha' hb').mpr (.inr ⟨rfl, ha, hb⟩)
  have hc : Mirror.correction a b 1 = 1 := by simp [Mirror.correction]
  rw [hc, hl, hz, mul_one, mul_one, mul_one] at ht
  rw [mul_one] at he
  have hp := bead_add_gap (2*a) (2*b) 2 (by omega)
  omega

end Run
