import RunOrbit

/-!
# Unordered pairs of distinct mirror images

Reversal descends to an involution on primitive rotation classes. Its fixed
classes are precisely those carrying reflection parameters. Every other class
belongs to the two-element set consisting of itself and its mirror image.
-/

namespace Run

variable {r a b : ℕ} [NeZero r]

/-- Reverse the direction, keeping the same distinguished one-run. -/
def reverseRuns (p : Runs r a b) : Runs r a b :=
  (p.1.reindex (Equiv.subLeft 0), p.2.reindex (Equiv.subLeft (-1)))

theorem reverse_twice (p : Runs r a b) : reverseRuns (reverseRuns p) = p := by
  apply runs_ext
  intro i
  change p.1.len (0-(0-i)) = p.1.len i ∧ p.2.len (-1-(-1-i)) = p.2.len i
  rw [sub_sub_cancel, sub_sub_cancel]
  exact ⟨rfl,rfl⟩

theorem reverse_rotate (p : Runs r a b) (t : ZMod r) :
    reverseRuns (rotate p t) = rotate (reverseRuns p) (-t) := by
  apply runs_ext
  intro i
  change p.1.len (0-i+t) = p.1.len (0-(i + -t)) ∧
    p.2.len (-1-i+t) = p.2.len (-1-(i + -t))
  rw [show 0-i+t = 0-(i + -t) by abel, show -1-i+t = -1-(i + -t) by abel]
  exact ⟨rfl,rfl⟩

theorem primitive_reverse {p : Runs r a b} (hp : Primitive p) :
    Primitive (reverseRuns p) := by
  intro t ht
  have he := congrArg reverseRuns (stable_iff.mp ht)
  rw [reverse_rotate, reverse_twice] at he
  exact neg_eq_zero.mp (hp _ (stable_iff.mpr he))

theorem reflect_iff_reverse (p : Runs r a b) (s : ZMod r) :
    Reflect p s ↔ rotate p s = reverseRuns p := by
  rw [rotate_eq_iff]
  constructor
  · intro hs i
    change p.1.len (i+s) = p.1.len (0-i) ∧ p.2.len (i+s) = p.2.len (-1-i)
    constructor
    · rw [show i+s = s-(0-i) by abel]
      exact (hs _).1
    · rw [show i+s = s-1-(-1-i) by abel]
      exact (hs _).2
  · intro hs i
    have hx : p.1.len (0-i+s) = p.1.len (0-(0-i)) := (hs (0-i)).1
    have hy : p.2.len (-1-i+s) = p.2.len (-1-(-1-i)) := (hs (-1-i)).2
    rw [sub_sub_cancel, show 0-i+s = s-i by abel] at hx
    rw [sub_sub_cancel, show -1-i+s = s-1-i by abel] at hy
    exact ⟨hx,hy⟩

abbrev Necklace (r a b : ℕ) [NeZero r] := Classes (fun p : Runs r a b => Primitive p)
abbrev Reflective (r a b : ℕ) [NeZero r] :=
  Classes (fun p : Runs r a b => Primitive p ∧ SelfMirror p)

def necklaceOf (p : Runs r a b) (hp : Primitive p) : Necklace r a b :=
  Quotient.mk (rotationSetoid _) ⟨p,hp⟩

/-- The mirror image is independent of the chosen starting run. -/
def mirror : Necklace r a b → Necklace r a b :=
  Quotient.map (fun p => ⟨reverseRuns p.val, primitive_reverse p.property⟩) (by
    rintro p q ⟨t,ht⟩
    exact ⟨-t, (reverse_rotate p.val t).symm.trans (congrArg reverseRuns ht)⟩)

theorem mirror_necklaceOf (p : Runs r a b) (hp : Primitive p) :
    mirror (necklaceOf p hp) = necklaceOf (reverseRuns p) (primitive_reverse hp) := rfl

theorem mirror_involution (c : Necklace r a b) : mirror (mirror c) = c := by
  refine Quotient.inductionOn c ?_
  intro p
  apply Quotient.sound
  exact ⟨0,(rotate_zero _).trans (reverse_twice p.val)⟩

theorem mirror_fixed_iff (p : Runs r a b) (hp : Primitive p) :
    mirror (necklaceOf p hp) = necklaceOf p hp ↔ SelfMirror p := by
  rw [eq_comm, mirror_necklaceOf]
  change (Quotient.mk (rotationSetoid (fun u : Runs r a b => Primitive u)) ⟨p,hp⟩ =
    Quotient.mk _ ⟨reverseRuns p, primitive_reverse hp⟩) ↔ _
  rw [Quotient.eq]
  exact exists_congr (fun s => (reflect_iff_reverse p s).symm)

private def forgetSelf : Reflective r a b → Necklace r a b :=
  Quotient.map (fun p => ⟨p.val,p.property.1⟩) (by
    rintro p q ⟨t,ht⟩
    exact ⟨t,ht⟩)

private theorem forgetSelf_injective : Function.Injective (forgetSelf (r := r) (a := a) (b := b)) := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  intro p q h
  have hh := Quotient.exact h
  apply Quotient.sound
  exact hh

private theorem forgetSelf_fixed (c : Reflective r a b) :
    mirror (forgetSelf c) = forgetSelf c := by
  refine Quotient.inductionOn c ?_
  intro p
  exact (mirror_fixed_iff p.val p.property.1).mpr p.property.2

/-- The previously defined reflective quotient is exactly the fixed subset. -/
noncomputable def fixedEquiv (r a b : ℕ) [NeZero r] :
    Reflective r a b ≃ {c : Necklace r a b // mirror c = c} := by
  let f (c : Reflective r a b) : {c : Necklace r a b // mirror c = c} :=
    ⟨forgetSelf c,forgetSelf_fixed c⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have hh := congrArg Subtype.val h
    exact forgetSelf_injective hh
  · rintro ⟨c,hc⟩
    have h : SelfMirror c.out.val := (mirror_fixed_iff _ c.out.property).mp (by
      change mirror (Quotient.mk _ c.out) = Quotient.mk _ c.out
      rw [Quotient.out_eq]
      exact hc)
    exact ⟨Quotient.mk _ ⟨c.out.val,c.out.property,h⟩, Subtype.ext (Quotient.out_eq c)⟩

abbrev Chiral (r a b : ℕ) [NeZero r] := {c : Necklace r a b // mirror c ≠ c}

/-- The unordered pair is a set of two distinct rotation classes. -/
abbrev MirrorPair (r a b : ℕ) [NeZero r] :=
  {S : Set (Necklace r a b) // ∃ c : Chiral r a b, S = {c.val, mirror c.val}}

def pairOf (c : Chiral r a b) : MirrorPair r a b := ⟨{c.val, mirror c.val}, c, rfl⟩

def flip (c : Chiral r a b) : Chiral r a b :=
  ⟨mirror c.val, by rw [mirror_involution]; exact Ne.symm c.property⟩

theorem pair_flip (c : Chiral r a b) : pairOf (flip c) = pairOf c := by
  apply Subtype.ext
  change {mirror c.val, mirror (mirror c.val)} = ({c.val, mirror c.val} : Set _)
  rw [mirror_involution, Set.pair_comm]

theorem same_pair_iff (x y : Chiral r a b) :
    pairOf x = pairOf y ↔ x = y ∨ x = flip y := by
  constructor
  · intro h
    have hh : x.val ∈ (pairOf y).val := by rw [← h]; exact Set.mem_insert _ _
    change x.val ∈ ({y.val, mirror y.val} : Set _) at hh
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hh
    exact hh.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he)
  · rintro (rfl | rfl)
    · rfl
    · exact pair_flip _

private noncomputable def first (p : MirrorPair r a b) : Chiral r a b :=
  Classical.choose p.property

private theorem pair_first (p : MirrorPair r a b) : pairOf (first p) = p :=
  Subtype.ext (Classical.choose_spec p.property).symm

private noncomputable def select (w : Bool × MirrorPair r a b) : Chiral r a b :=
  if w.1 then flip (first w.2) else first w.2

private theorem pair_select (w : Bool × MirrorPair r a b) : pairOf (select w) = w.2 := by
  unfold select
  split
  · rw [pair_flip, pair_first]
  · exact pair_first _

/-- Each unordered pair has exactly two possible choices of one of its members. -/
noncomputable def orient (r a b : ℕ) [NeZero r] : Bool × MirrorPair r a b ≃ Chiral r a b := by
  refine Equiv.ofBijective select ⟨?_,?_⟩
  · rintro ⟨i,p⟩ ⟨j,q⟩ h
    have he : p = q := (pair_select _).symm.trans ((congrArg pairOf h).trans (pair_select _))
    subst q
    have hne : flip (first p) ≠ first p := fun eq => (first p).property (congrArg Subtype.val eq)
    cases i <;> cases j
    · rfl
    · exact (hne h.symm).elim
    · exact (hne h).elim
    · rfl
  · intro x
    rcases (same_pair_iff _ _).mp (pair_first (pairOf x)).symm with h | h
    · exact ⟨(false,pairOf x), h.symm⟩
    · exact ⟨(true,pairOf x), h.symm⟩

noncomputable def pairs (a b r : ℕ) : ℕ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    Nat.card (MirrorPair r a b)

theorem mirror_partition (a b r : ℕ) : M a b r = L a b r + 2 * pairs a b r := by
  classical
  by_cases h : r = 0
  · simp [h,M,L,pairs]
  let _ : NeZero r := ⟨h⟩
  have he := Nat.card_congr (Equiv.sumCompl (fun c : Necklace r a b => mirror c = c))
  rw [Nat.card_sum, ← Nat.card_congr (fixedEquiv r a b), ← Nat.card_congr (orient r a b),
    Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at he
  rw [M, L, pairs, dif_neg h, dif_neg h, dif_neg h]
  exact he.symm

/-- The indexed formula, with the two counts defined by actual run tuples. -/
theorem indexed_pairs (r a b : ℕ) [NeZero r] :
    Nat.card {p : Runs r a b // Primitive p} - Nat.card (PrimitiveMarked r a b) =
      (2*r) * pairs a b r := by
  rw [card_primitive, card_primitive_marked, mirror_partition, Nat.mul_add,
    Nat.add_sub_cancel_left, ← Nat.mul_assoc, Nat.mul_comm r 2]

end Run
