import RunRoots
import MirrorParity

/-!
# Counting primitive reflection types with a signed weight

A fixed run contributes +1 if its length is odd and -1 if its length is
even. There are two fixed runs altogether. Lifting the mark through multiple
repeats may change which run is fixed. Summing over the lifts first avoids
any assumption about the parity of the repetition number.
-/

namespace Run
open Mirror

variable {d r a b : ℕ} [NeZero d] [NeZero r]

private theorem rotate_row_weight (x : Row (ZMod r) a) (s t : ZMod r) :
    rowWeight (x.reindex (Equiv.addRight t)) (s-t-t) = rowWeight x s := by
  unfold rowWeight
  rw [← Equiv.sum_comp (Equiv.addRight t) (fun i => if s = i+i then score (x.len i) else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have he : s-t-t = i+i ↔ s = (i+t)+(i+t) := by
    rw [sub_eq_iff_eq_add, sub_eq_iff_eq_add, show i+i+t+t = i+t+(i+t) by abel]
  rw [if_congr he rfl rfl]
  rfl

theorem weight_rotate (p : Runs r a b) (s t : ZMod r) :
    weight (rotate p t) (s-t-t) = weight p s := by
  unfold weight rotate
  rw [show s-t-t-1 = s-1-t-t by abel, rotate_row_weight, rotate_row_weight]

private theorem sum_lift_indicator (y : ZMod (d*r)) (s : ZMod r) (c : ℤ) :
    (∑ i : Fin d, if liftIndex d r (i,s) = y then c else 0) =
      if s = reduce d r y then c else 0 := by
  obtain ⟨⟨j,t⟩,rfl⟩ := (liftIndex d r).surjective y
  rw [reduce_liftIndex]
  by_cases h : s = t
  · subst t
    simp
  · simp [h]

private theorem sum_reduced_int (d : ℕ) [NeZero d] (f : ZMod r → ℤ) :
    ∑ s : ZMod (d*r), f (reduce d r s) = (d : ℤ) * ∑ t, f t := by
  rw [← (liftIndex d r).sum_comp (fun s => f (reduce d r s)), Fintype.sum_prod_type]
  simp only [reduce_liftIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- A fixed index in the smaller row lifts to d indices in all. Each lifted
index is fixed for precisely one lift of its reflection parameter. -/
theorem row_weight_lift (x : Row (ZMod r) a) (s : ZMod r) (u : ZMod (d*r)) :
    (∑ j : Fin d, rowWeight (x.repeat d) (liftIndex d r (j,s) - u)) =
      (d : ℤ) * rowWeight x (s - reduce d r u) := by
  unfold rowWeight
  rw [Finset.sum_comm]
  simp only [sub_eq_iff_eq_add, sum_lift_indicator, Row.repeat, map_add]
  exact sum_reduced_int d
    (fun i : ZMod r => if s = i + i + reduce d r u then score (x.len i) else 0)

theorem weight_lift (d : ℕ) [NeZero d] (p : Runs r a b) (s : ZMod r) :
    (∑ j : Fin d, weight (repeatRuns d p) (liftIndex d r (j,s))) =
      (d : ℤ) * weight p s := by
  have h := row_weight_lift p.1 s (0 : ZMod (d*r))
  simp only [map_zero, sub_zero] at h
  unfold weight repeatRuns
  rw [Finset.sum_add_distrib, h, row_weight_lift, map_one, mul_add]

/-- Number of primitive rotation classes with a mark of the specified weight. -/
noncomputable def ofWeight (v : ℤ) (a b r : ℕ) : ℕ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    Nat.card (Classes (hasMark (fun (p : Runs r a b) s => weight p s = v)))

noncomputable def bead := ofWeight 2
noncomputable def gap := ofWeight (-2)

noncomputable def delta (a b r : ℕ) : ℤ :=
  if a % 2 = b % 2 then (bead a b r : ℤ) - gap a b r else 0

theorem count_weight (r a b : ℕ) [NeZero r] (v : ℤ) :
    Nat.card {z : PrimitiveMarked r a b // weight z.val.val.1 z.val.val.2 = v} =
      r * ofWeight v a b r := by
  rw [ofWeight, dif_neg (NeZero.ne r)]
  apply card_primitive_filtered (fun p s => weight p s = v)
  intro p s t _ h
  exact (weight_rotate p s t).trans h

private theorem indicator_sum {X : Type} [Fintype X] (P : X → Prop) [DecidablePred P] :
    (∑ x, if P x then (1 : ℤ) else 0) = ↑(Nat.card {x : X // P x}) := by
  rw [← Finset.sum_filter,
    Finset.sum_subtype _ (p := P) (F := inferInstance) (by intro x; simp), Nat.card_eq_fintype_card]
  simp

/-- At even size every primitive reflective class contributes to one type. -/
theorem bead_add_gap (a b r : ℕ) (hp : a%2 = b%2) :
    bead a b r + gap a b r = L a b r := by
  by_cases hr : r = 0
  · simp [bead, gap, ofWeight, L, hr]
  let _ : NeZero r := ⟨hr⟩
  let _ := Fintype.ofFinite (PrimitiveMarked r a b)
  let w (z : PrimitiveMarked r a b) := weight z.val.val.1 z.val.val.2
  have h (z : PrimitiveMarked r a b) :
      (if w z = 2 then (1:ℤ) else 0) + (if w z = -2 then 1 else 0) = 1 := by
    have he : w z = 2 ∨ w z = -2 := weight_even z.val.property hp
    split <;> split <;> omega
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun z _ => h z)
  rw [Finset.sum_add_distrib, indicator_sum (fun z => w z = 2), indicator_sum (fun z => w z = -2),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
    card_primitive_marked] at hs
  unfold w at hs
  rw [count_weight, count_weight, ← Nat.cast_add, ← Nat.mul_add] at hs
  exact Nat.mul_left_cancel (NeZero.pos r) (Int.natCast_inj.mp hs)

/-- Sum the signed marks over primitive tuples, before removing the start. -/
theorem primitive_weight_sum (r a b : ℕ) [NeZero r] :
    finiteSum (fun z : PrimitiveMarked r a b => weight z.val.val.1 z.val.val.2) =
      2 * (r : ℤ) * delta a b r := by
  let _ := Fintype.ofFinite (PrimitiveMarked r a b)
  rw [finiteSum_eq]
  by_cases hp : a%2 = b%2
  · let w (z : PrimitiveMarked r a b) := weight z.val.val.1 z.val.val.2
    have h (z : PrimitiveMarked r a b) :
        weight z.val.val.1 z.val.val.2 =
          2 * ((if w z = 2 then (1:ℤ) else 0) - (if w z = -2 then 1 else 0)) := by
      change w z = _
      have he : w z = 2 ∨ w z = -2 := weight_even z.val.property hp
      split <;> split <;> omega
    rw [Finset.sum_congr rfl (fun z _ => h z), ← Finset.mul_sum, Finset.sum_sub_distrib,
      indicator_sum (fun z => w z = 2), indicator_sum (fun z => w z = -2)]
    unfold w
    rw [count_weight, count_weight, delta, if_pos hp, Nat.cast_mul, Nat.cast_mul,
      ← mul_sub, ← mul_assoc]
    rfl
  · rw [delta, if_neg hp, mul_zero]
    exact Finset.sum_eq_zero fun z _ => weight_odd z.val.property hp

theorem weight_period_at {R A B : ℕ} [NeZero R] (hr : R = d*r) (ha : A = d*a)
    (hb : B = d*b) :
    finiteSum (fun z : MarkedAt R A B r => weight z.val.val.1 z.val.val.2) =
      2 * (R : ℤ) * delta a b r := by
  subst R A B
  let _ := Fintype.ofFinite (PrimitiveMarked r a b)
  rw [← finiteSum_comp (markedRootEquiv d r a b), finiteSum_eq,
    Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ z : PrimitiveMarked r a b, ∑ j : Fin d,
    weight (repeatRuns d z.val.val.1) (liftIndex d r (j,z.val.val.2))) = _
  simp only [weight_lift]
  rw [← Finset.mul_sum, ← finiteSum_eq, primitive_weight_sum, Nat.cast_mul]
  ring

/-- The signed partition identity. The denominator k*r reflects the choice
of indexed start on the full-sized tuple, and 2 is the weight per axis. -/
theorem weighted_roots (a b r k : ℕ) [NeZero r] [NeZero k]
    (hg : Nat.gcd a (Nat.gcd b r) = 1) :
    let _ : Fintype (Marked (k*r) (k*a) (k*b)) := Fintype.ofFinite _
    (∑ z : Marked (k*r) (k*a) (k*b), weight z.val.1 z.val.2) =
      2 * (↑(k*r : ℕ) : ℤ) * ∑ i ∈ k.divisors, delta (i*a) (i*b) (i*r) := by
  intro _
  rw [← finiteSum_eq, period_partition hg (fun z : Marked (k*r) (k*a) (k*b) => z.val.1),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h₁,h₂,h⟩ := divisor_scale hi
  let _ : NeZero i := ⟨h₁.ne'⟩
  let _ : NeZero (k/i) := ⟨h₂.ne'⟩
  exact weight_period_at (h r) (h a) (h b)

end Run
