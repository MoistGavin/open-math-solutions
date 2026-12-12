import RunCore
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Repeating a tuple and lifting its reflection parameters

Reduction from d*r indices to r indices commutes with both reflection maps.
Each smaller index has one lift for each element of Fin d. Consequently a
marked repeated tuple has d possible marks per smaller reflection, even
when the smaller tuple already has a nontrivial rotational symmetry.
-/

namespace Run

/-- Reduction from d copies of r positions to one copy. -/
def reduce (d r : ℕ) : ZMod (d*r) →+* ZMod r :=
  ZMod.castHom (dvd_mul_left r d) (ZMod r)

theorem reduce_surjective (d r : ℕ) : Function.Surjective (reduce d r) :=
  ZMod.castHom_surjective _

private def residue (n : ℕ) [NeZero n] : Fin n ≃ ZMod n where
  toFun i := ↑i.val
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv z := ZMod.natCast_zmod_val z

/-- Lift the residue s into block i at position s.val + r*i. -/
def liftIndex (d r : ℕ) [NeZero d] [NeZero r] : Fin d × ZMod r ≃ ZMod (d*r) :=
  ((Equiv.prodCongr (Equiv.refl (Fin d)) (residue r).symm).trans
    finProdFinEquiv).trans (residue (d*r))

variable {d r a b : ℕ} [NeZero d] [NeZero r]

theorem liftIndex_apply (i : Fin d) (s : ZMod r) :
    liftIndex d r (i,s) = (s.val : ZMod (d*r)) + (r : ZMod (d*r)) * (i.val : ZMod (d*r)) := by
  change (↑(s.val + r*i.val) : ZMod (d*r)) = _
  rw [Nat.cast_add, Nat.cast_mul]

theorem reduce_liftIndex (i : Fin d) (s : ZMod r) :
    reduce d r (liftIndex d r (i,s)) = s := by
  rw [liftIndex_apply, map_add, map_mul, map_natCast, map_natCast, ZMod.natCast_self,
    zero_mul, add_zero, ZMod.natCast_zmod_val]

theorem liftIndex_residue (s : ZMod (d*r)) :
    ((liftIndex d r).symm s).2 = reduce d r s := by
  obtain ⟨⟨i,t⟩, rfl⟩ := (liftIndex d r).surjective s
  rw [Equiv.symm_apply_apply, reduce_liftIndex]

theorem sum_reduced (d : ℕ) [NeZero d] (f : ZMod r → ℕ) :
    ∑ s : ZMod (d*r), f (reduce d r s) = d * ∑ t, f t := by
  rw [← (liftIndex d r).sum_comp (fun s => f (reduce d r s)), Fintype.sum_prod_type]
  simp only [reduce_liftIndex, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

/-- Reading a function along the d equal blocks is determined by its values
on the first block. No weight condition or positivity is needed here. -/
theorem first_block (d r : ℕ) [NeZero d] [NeZero r] (f : ZMod (d*r) → ℕ)
    (hf : ∀ i, f (i+r) = f i) (s : ZMod (d*r)) :
    f (↑(reduce d r s).val) = f s := by
  have step (t : ZMod (d*r)) (k : ℕ) : f (t + r*(k : ZMod (d*r))) = f t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, hf, ih]
  obtain ⟨⟨i,t⟩, rfl⟩ := (liftIndex d r).surjective s
  rw [reduce_liftIndex, liftIndex_apply, step]

theorem periodic_total (d r : ℕ) [NeZero d] [NeZero r] (x : Row (ZMod (d*r)) a)
    (hx : ∀ i, x.len (i+r) = x.len i) :
    d * ∑ i : ZMod r, x.len (↑i.val) = a := by
  rw [← sum_reduced d (fun i : ZMod r => x.len (↑i.val))]
  simp only [first_block d r x.len hx, x.total]

theorem stable_divides (d r : ℕ) [NeZero d] [NeZero r] (p : Runs (d*r) a b)
    (hp : Stable p r) : d ∣ a ∧ d ∣ b :=
  ⟨⟨_, (periodic_total d r p.1 (fun i => (hp i).1)).symm⟩,
    ⟨_, (periodic_total d r p.2 (fun i => (hp i).2)).symm⟩⟩

def Row.repeat (d : ℕ) [NeZero d] (x : Row (ZMod r) a) : Row (ZMod (d*r)) (d*a) where
  len i := x.len (reduce d r i)
  positive i := x.positive (reduce d r i)
  total := by rw [sum_reduced, x.total]

private def Row.block (d r : ℕ) [NeZero d] [NeZero r] (x : Row (ZMod (d*r)) (d*a))
    (hx : ∀ i, x.len (i+r) = x.len i) : Row (ZMod r) a where
  len i := x.len (↑i.val)
  positive i := x.positive (↑i.val)
  total := Nat.mul_left_cancel (NeZero.pos d) (periodic_total d r x hx)

/-- Repeat both rows d times. -/
def repeatRuns (d : ℕ) [NeZero d] (p : Runs r a b) : Runs (d*r) (d*a) (d*b) :=
  (p.1.repeat d, p.2.repeat d)

theorem stable_repeat_iff (p : Runs r a b) (s : ZMod (d*r)) :
    Stable (repeatRuns d p) s ↔ Stable p (reduce d r s) := by
  unfold Stable
  simp only [repeatRuns, Row.repeat, map_add]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := reduce_surjective d r j
    exact h i
  · intro h i
    exact h _

theorem reflect_repeat_iff (p : Runs r a b) (s : ZMod (d*r)) :
    Reflect (repeatRuns d p) s ↔ Reflect p (reduce d r s) := by
  unfold Reflect
  simp only [repeatRuns, Row.repeat, map_sub, map_one]
  constructor
  · intro h j
    obtain ⟨i,rfl⟩ := reduce_surjective d r j
    exact h i
  · intro h i
    exact h _

theorem stable_repeat (d : ℕ) [NeZero d] (p : Runs r a b) : Stable (repeatRuns d p) r := by
  rw [stable_repeat_iff, map_natCast, ZMod.natCast_self]
  exact stable_zero _

abbrev Repeated (d r a b : ℕ) [NeZero d] [NeZero r] :=
  {p : Runs (d*r) (d*a) (d*b) // Stable p r}

def block (d r : ℕ) [NeZero d] [NeZero r] (p : Repeated d r a b) : Runs r a b :=
  (p.val.1.block d r (fun i => (p.property i).1),
   p.val.2.block d r (fun i => (p.property i).2))

theorem repeat_block (p : Repeated d r a b) : repeatRuns d (block d r p) = p.val :=
  runs_ext fun i => ⟨first_block d r p.val.1.len (fun j => (p.property j).1) i,
    first_block d r p.val.2.len (fun j => (p.property j).2) i⟩

theorem block_repeat (d : ℕ) [NeZero d] (p : Runs r a b) :
    block d r ⟨repeatRuns d p, stable_repeat d p⟩ = p := by
  apply runs_ext
  intro i
  simp only [block, Row.block, repeatRuns, Row.repeat, map_natCast, ZMod.natCast_zmod_val,
    and_self]

/-- The smaller block may itself be periodic. -/
def repeatEquiv (d r a b : ℕ) [NeZero d] [NeZero r] :
    Runs r a b ≃ Repeated d r a b where
  toFun p := ⟨repeatRuns d p, stable_repeat d p⟩
  invFun := block d r
  left_inv := block_repeat d
  right_inv p := Subtype.ext (repeat_block p)

theorem card_repeated (d r a b : ℕ) [NeZero d] [NeZero r] :
    Nat.card (Repeated d r a b) = Nat.card (Runs r a b) :=
  Nat.card_congr (repeatEquiv d r a b).symm

/-- For each fixed smaller tuple, remember a block number as well as a mark. -/
def liftAxis (d : ℕ) [NeZero d] (p : Runs r a b) :
    Fin d × Axis p ≃ Axis (repeatRuns d p) where
  toFun w := ⟨liftIndex d r (w.1,w.2.val), (reflect_repeat_iff _ _).mpr
    (by rw [reduce_liftIndex]; exact w.2.property)⟩
  invFun s := ⟨((liftIndex d r).symm s.val).1, ⟨reduce d r s.val,
    (reflect_repeat_iff _ _).mp s.property⟩⟩
  left_inv w := by
    dsimp
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Subtype.ext (reduce_liftIndex _ _))
  right_inv s := by
    apply Subtype.ext
    dsimp
    rw [← liftIndex_residue]
    exact Equiv.apply_symm_apply _ _

theorem card_axis_repeat (d : ℕ) [NeZero d] (p : Runs r a b) :
    Nat.card (Axis (repeatRuns d p)) = d * Nat.card (Axis p) := by
  rw [Nat.card_congr (liftAxis d p).symm, Nat.card_prod, Nat.card_fin]

abbrev RepeatedMarked (d r a b : ℕ) [NeZero d] [NeZero r] :=
  {w : Runs (d*r) (d*a) (d*b) × ZMod (d*r) // Stable w.1 r ∧ Reflect w.1 w.2}

/-- Simultaneously lift the indexed tuple and the marked reflection. -/
def liftMarked (d r a b : ℕ) [NeZero d] [NeZero r] :
    Fin d × Marked r a b ≃ RepeatedMarked d r a b where
  toFun w := ⟨(repeatRuns d w.2.val.1, liftIndex d r (w.1,w.2.val.2)),
    stable_repeat d _, (reflect_repeat_iff _ _).mpr
      (by rw [reduce_liftIndex]; exact w.2.property)⟩
  invFun z := ⟨((liftIndex d r).symm z.val.2).1,
    ⟨(block d r ⟨z.val.1,z.property.1⟩, reduce d r z.val.2),
      (reflect_repeat_iff _ _).mp (by rw [repeat_block]; exact z.property.2)⟩⟩
  left_inv w := by
    dsimp
    rw [Equiv.symm_apply_apply]
    exact Prod.ext rfl (Subtype.ext (Prod.ext (block_repeat _ _) (reduce_liftIndex _ _)))
  right_inv z := by
    apply Subtype.ext
    dsimp
    rw [repeat_block, ← liftIndex_residue]
    exact Prod.ext rfl (Equiv.apply_symm_apply _ _)

/-- The d multiplier in the numerator for indexed reflection marks. -/
theorem card_repeated_marked (d r a b : ℕ) [NeZero d] [NeZero r] :
    Nat.card (RepeatedMarked d r a b) = d * Nat.card (Marked r a b) := by
  rw [Nat.card_congr (liftMarked d r a b).symm, Nat.card_prod, Nat.card_fin]

end Run
