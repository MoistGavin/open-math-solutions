import RunPeriod
import RunOrbit
import RunPositive

/-!
# Partitioning indexed and reflection-marked tuples by primitive root

A tuple whose least period is m has a unique primitive block with m runs of
each color. If it is marked, the parameter additionally records the block in
which the lift lies. Summing over divisor scales gives both partition identities.
-/

namespace Run

abbrev PeriodAt (r a b m : ℕ) [NeZero r] :=
  {p : Runs r a b // period p = m}

abbrev MarkedAt (r a b m : ℕ) [NeZero r] :=
  {w : Marked r a b // period w.val.1 = m}

variable {d r a b : ℕ} [NeZero d] [NeZero r]

private def withPeriod (d r : ℕ) [NeZero d] [NeZero r] (p : PeriodAt (d*r) (d*a) (d*b) r) :
    Repeated d r a b :=
  ⟨p.val,(period_dvd_iff p.val r).mp (by rw [p.property])⟩

private theorem primitive_block (p : PeriodAt (d*r) (d*a) (d*b) r) :
    Primitive (block d r (withPeriod d r p)) := by
  rw [← period_eq_iff, ← period_repeat d, repeat_block]
  exact p.property

/-- Recover the shorter primitive block, with its specified start. -/
def rootEquiv (d r a b : ℕ) [NeZero d] [NeZero r] :
    {p : Runs r a b // Primitive p} ≃ PeriodAt (d*r) (d*a) (d*b) r where
  toFun p := ⟨repeatRuns d p.val, (period_repeat _ _).trans ((period_eq_iff _).mpr p.property)⟩
  invFun p := ⟨block d r (withPeriod d r p), primitive_block p⟩
  left_inv p := Subtype.ext (block_repeat d p.val)
  right_inv p := Subtype.ext (repeat_block (withPeriod d r p))

private def withMarkedPeriod (d r : ℕ) [NeZero d] [NeZero r]
    (z : MarkedAt (d*r) (d*a) (d*b) r) : RepeatedMarked d r a b :=
  ⟨z.val.val,(period_dvd_iff z.val.val.1 r).mp (by rw [z.property]), z.val.property⟩

/-- Recover both the shorter primitive marked block and the lift index. -/
def markedRootEquiv (d r a b : ℕ) [NeZero d] [NeZero r] :
    Fin d × PrimitiveMarked r a b ≃ MarkedAt (d*r) (d*a) (d*b) r where
  toFun x := ⟨⟨(repeatRuns d x.2.val.val.1, liftIndex d r (x.1,x.2.val.val.2)),
      (reflect_repeat_iff _ _).mpr (by rw [reduce_liftIndex]; exact x.2.val.property)⟩,
      (period_repeat _ _).trans ((period_eq_iff _).mpr x.2.property)⟩
  invFun z := ⟨((liftMarked d r a b).symm (withMarkedPeriod d r z)).1,
    ⟨((liftMarked d r a b).symm (withMarkedPeriod d r z)).2,
      primitive_block (d := d) (r := r) (a := a) (b := b) ⟨z.val.val.1,z.property⟩⟩⟩
  left_inv x := by
    have h := (liftMarked d r a b).symm_apply_apply (x.1,x.2.val)
    have hf := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    exact Prod.ext hf (Subtype.ext hs)
  right_inv z := by
    have h := (liftMarked d r a b).apply_symm_apply (withMarkedPeriod d r z)
    have he := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext he)

theorem card_period_at {R A B : ℕ} [NeZero R] (hr : R = d*r) (ha : A = d*a)
    (hb : B = d*b) : Nat.card (PeriodAt R A B r) = r * M a b r := by
  subst R A B
  rw [Nat.card_congr (rootEquiv d r a b).symm, card_primitive]

theorem card_marked_at {R A B : ℕ} [NeZero R] (hr : R = d*r) (ha : A = d*a)
    (hb : B = d*b) : Nat.card (MarkedAt R A B r) = R * L a b r := by
  subst R A B
  rw [Nat.card_congr (markedRootEquiv d r a b).symm, Nat.card_prod, Nat.card_fin,
    card_primitive_marked, Nat.mul_assoc]

theorem divisor_scale {i k : ℕ} (hi : i ∈ k.divisors) :
    0 < i ∧ 0 < k/i ∧ ∀ t, k*t = k/i*(i*t) := by
  have hd := Nat.dvd_of_mem_divisors hi
  have hk := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hi).2
  have hpos := Nat.pos_of_mem_divisors hi
  refine ⟨hpos, Nat.div_pos (Nat.le_of_dvd hk hd) hpos, ?_⟩
  intro t
  rw [← Nat.mul_assoc, Nat.div_mul_cancel hd]

theorem card_runs (r a b : ℕ) [NeZero r] (ha : 0 < a) (hb : 0 < b) :
    Nat.card (Runs r a b) = (a-1).choose (r-1) * (b-1).choose (r-1) := by
  have h : 0 < Fintype.card (ZMod r) := (ZMod.card r).symm ▸ NeZero.pos r
  rw [Nat.card_prod, Row.card _ _ h ha, Row.card _ _ h hb, ZMod.card]

/-- The unmarked partition identity on a ray with coprime base parameters. -/
theorem primitive_roots (a b r k : ℕ) (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b)
    (hg : Nat.gcd a (Nat.gcd b r) = 1) (hk : 0 < k) :
    (∑ i ∈ k.divisors, (i*r)*M (i*a) (i*b) (i*r)) =
      (k*a-1).choose (k*r-1) * (k*b-1).choose (k*r-1) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  rw [← card_runs (k*r) (k*a) (k*b) (Nat.mul_pos hk (hr.trans_le ha))
    (Nat.mul_pos hk (hr.trans_le hb)), ← finiteSum_one,
    period_partition hg (fun p : Runs (k*r) (k*a) (k*b) => p)]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h₁,h₂,h⟩ := divisor_scale hi
  let _ : NeZero i := ⟨h₁.ne'⟩
  let _ : NeZero (k/i) := ⟨h₂.ne'⟩
  rw [finiteSum_one]
  exact (card_period_at (h r) (h a) (h b)).symm

/-- The marked partition identity. Every divisor scale contributes k*r
choices per primitive reflective class, regardless of the scale. -/
theorem marked_roots (a b r k : ℕ) [NeZero r] [NeZero k] (hg : Nat.gcd a (Nat.gcd b r) = 1) :
    Nat.card (Marked (k*r) (k*a) (k*b)) =
      (k*r) * ∑ i ∈ k.divisors, L (i*a) (i*b) (i*r) := by
  rw [← finiteSum_one, period_partition hg (fun z : Marked (k*r) (k*a) (k*b) => z.val.1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h₁,h₂,h⟩ := divisor_scale hi
  let _ : NeZero i := ⟨h₁.ne'⟩
  let _ : NeZero (k/i) := ⟨h₂.ne'⟩
  rw [finiteSum_one]
  exact card_marked_at (h r) (h a) (h b)

end Run
