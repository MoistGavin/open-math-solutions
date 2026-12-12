import RunFixed
import RunPairs
import RunRoots
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Explicit formulas for primitive run necklaces

Use Möbius inversion on normalized rays. The number of reflective classes
below a scale j equals the sum of L over its divisors, while the count S
of indexed, marked pairs has an extra factor j*r. Inverting at scale k
introduces k/j lifts, exactly the divisor d in H.
-/

namespace Run

open scoped ArithmeticFunction.Moebius

/-- All indexed tuples, before removing repetitions. -/
def T (a b r : ℕ) : ℕ := C a r * C b r

theorem card_runs_explicit (r a b : ℕ) [NeZero r] : Nat.card (Runs r a b) = T a b r := by
  rw [Nat.card_prod, card_compositions, card_compositions, ZMod.card, T]

/-- Möbius sum for primitive indexed tuples. -/
noncomputable def P (a b r : ℕ) : ℤ :=
  ∑ d ∈ (a.gcd (b.gcd r)).divisors, μ d * (T (a/d) (b/d) (r/d) : ℤ)

/-- Möbius sum for primitive indexed tuples with a reflection mark. -/
noncomputable def H (a b r : ℕ) : ℤ :=
  ∑ d ∈ (a.gcd (b.gcd r)).divisors, μ d * (d : ℤ) * (S (a/d) (b/d) (r/d) : ℤ)

private theorem invert {f g : ℕ → ℕ} (h : ∀ n > 0, ∑ i ∈ n.divisors, f i = g n)
    {k : ℕ} (hk : 0 < k) :
    (∑ d ∈ k.divisors, μ d * (g (k/d) : ℤ)) = (f k : ℤ) := by
  have h' (n : ℕ) (hn : 0 < n) : (∑ i ∈ n.divisors, (f i : ℤ)) = (g n : ℤ) := by
    rw [← Nat.cast_sum, h n hn]
  have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp h' k hk
  simp only [Int.cast_id] at hinv
  rw [← Nat.sum_divisorsAntidiagonal (fun d j => μ d * (g j : ℤ))]
  exact hinv

private theorem div_scale {k d : ℕ} (hd : d ∈ k.divisors) (t : ℕ) :
    k*t/d = k/d*t := by
  obtain ⟨hp, _, h⟩ := divisor_scale hd
  rw [h t, mul_left_comm, Nat.mul_div_cancel_left _ hp]

private theorem scale_gcd (x : Mirror.Ray) (k : ℕ) :
    (k*x.a).gcd ((k*x.b).gcd (k*x.r)) = k := by
  rw [Nat.gcd_mul_left k x.b, Nat.gcd_mul_left, x.coprime, Nat.mul_one]

private theorem unmarked_ray (x : Mirror.Ray) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ n.divisors, (i*x.r) * x.eval M i = x.eval T n := by
  have hr := x.pos
  let _ : NeZero x.r := ⟨hr.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  unfold Mirror.Ray.eval
  rw [← card_runs_explicit,
    card_runs _ _ _ (Nat.mul_pos hn (hr.trans_le x.le_a)) (Nat.mul_pos hn (hr.trans_le x.le_b))]
  exact primitive_roots x.a x.b x.r n x.pos x.le_a x.le_b x.coprime hn

private theorem marked_ray (x : Mirror.Ray) (n : ℕ) (hn : 0 < n) :
    x.eval S n = (n*x.r) * ∑ i ∈ n.divisors, x.eval L i := by
  let _ : NeZero x.r := ⟨x.pos.ne'⟩
  let _ : NeZero n := ⟨hn.ne'⟩
  unfold Mirror.Ray.eval
  rw [← card_marked_explicit, marked_roots _ _ _ _ x.coprime]

variable {a b r : ℕ}

/-- The Möbius sum P counts r choices of initial run per primitive necklace. -/
theorem P_eq (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    P a b r = (r : ℤ) * M a b r := by
  obtain ⟨x,k,hk,rfl,rfl,rfl⟩ := Mirror.normalize hr ha hb
  rw [P, scale_gcd, ← Nat.cast_mul]
  refine Eq.trans ?_ (invert (unmarked_ray x) hk)
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [div_scale hd, div_scale hd, div_scale hd]

/-- The Möbius sum H counts r choices of initial run per reflective primitive necklace. -/
theorem H_eq (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    H a b r = (r : ℤ) * L a b r := by
  obtain ⟨x,k,hk,rfl,rfl,rfl⟩ := Mirror.normalize hr ha hb
  let g (n : ℕ) := ∑ i ∈ n.divisors, x.eval L i
  have hinv := invert (f := x.eval L) (g := g) (fun _ _ => rfl) hk
  rw [H, scale_gcd]
  change _ = (↑(k*x.r) : ℤ) * ↑(x.eval L k)
  rw [← hinv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [div_scale hd, div_scale hd, div_scale hd]
  change μ d * (d : ℤ) * (↑(x.eval S (k/d)) : ℤ) = _
  rw [marked_ray x _ (divisor_scale hd).2.1]
  have he : (↑(k*x.r) : ℤ) = (d : ℤ) * ↑(k/d*x.r) := by
    rw [← Nat.cast_mul, ← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)]
  rw [Nat.cast_mul (k/d*x.r), he]
  unfold g
  ring

theorem difference_eq (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    P a b r - H a b r = 2 * (r : ℤ) * pairs a b r := by
  rw [P_eq hr ha hb, H_eq hr ha hb, mirror_partition, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat]
  ring

/-- Exact integer formulas for the two desired cardinalities. -/
theorem mirror_counts (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    H a b r / (r : ℤ) = (L a b r : ℤ) ∧
    (P a b r - H a b r) / (2 * (r : ℤ)) = (pairs a b r : ℤ) := by
  rw [difference_eq hr ha hb, H_eq hr ha hb]
  have h : (r : ℤ) ≠ 0 := by omega
  exact ⟨Int.mul_ediv_cancel_left _ h, Int.mul_ediv_cancel_left _ (by omega)⟩

end Run
