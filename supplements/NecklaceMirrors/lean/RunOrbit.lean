import RunCore

/-!
# Counting genuine rotation classes of primitive run tuples

A class is a quotient for the relation of being cyclic shifts. For a
shift-closed predicate on primitive tuples, choosing a representative
exhibits its indexed elements as classes times cyclic indices.
-/

namespace Run

variable {r a b : ℕ} [NeZero r]

/-- Restrict rotation equivalence to any specified family of tuples. -/
def rotationSetoid (C : Runs r a b → Prop) : Setoid {p : Runs r a b // C p} where
  r p q := ∃ t, rotate p.val t = q.val
  iseqv := by
    constructor
    · intro p
      exact ⟨0, rotate_zero _⟩
    · rintro p q ⟨t, ht⟩
      exact ⟨-t, by rw [← ht, rotate_add, add_neg_cancel, rotate_zero]⟩
    · rintro p q u ⟨s, hs⟩ ⟨t, ht⟩
      exact ⟨s+t, by rw [← rotate_add, hs, ht]⟩

abbrev Classes (C : Runs r a b → Prop) := Quotient (rotationSetoid C)

private def project (C : Runs r a b → Prop) (p : {u : Runs r a b // C u}) : Classes C :=
  Quotient.mk (rotationSetoid C) p

/-- Choose the starting run in each primitive class. -/
noncomputable def chooseStart (C : Runs r a b → Prop)
    (hp : ∀ p, C p → Primitive p) (hc : ∀ p t, C p → C (rotate p t)) :
    ZMod r × Classes C ≃ {p : Runs r a b // C p} := by
  let f (w : ZMod r × Classes C) : {p : Runs r a b // C p} :=
    ⟨rotate w.2.out.val w.1, hc _ _ w.2.out.property⟩
  have pr (w : ZMod r × Classes C) : project C (f w) = w.2 := by
    refine Eq.trans ?_ (Quotient.out_eq w.2)
    exact (Quotient.sound (s := rotationSetoid C) (a := w.2.out) (b := f w)
      ⟨w.1,rfl⟩).symm
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · rintro ⟨s,c⟩ ⟨t,d⟩ he
    have hcd : c = d := (pr _).symm.trans ((congrArg (project C) he).trans (pr _))
    subst d
    have hst : s = t := rotate_injective (hp _ c.out.property) (congrArg Subtype.val he)
    exact Prod.ext hst rfl
  · intro p
    let c := project C p
    have h : project C c.out = project C p := Quotient.out_eq c
    obtain ⟨t, ht⟩ := Quotient.exact h
    exact ⟨(t,c), Subtype.ext ht⟩

theorem indexed_card (C : Runs r a b → Prop) (hp : ∀ p, C p → Primitive p)
    (hc : ∀ p t, C p → C (rotate p t)) :
    Nat.card {p : Runs r a b // C p} = r * Nat.card (Classes C) := by
  rw [Nat.card_congr (chooseStart C hp hc).symm, Nat.card_prod,
    Nat.card_eq_fintype_card (α := ZMod r), ZMod.card]

/-- All primitive classes, with the argument order (ones, zeros, runs). -/
noncomputable def M (a b r : ℕ) : ℕ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    Nat.card (Classes (fun p : Runs r a b => Primitive p))

/-- Primitive classes admitting a reflection. -/
noncomputable def L (a b r : ℕ) : ℕ :=
  if hr : r = 0 then 0 else
    letI : NeZero r := ⟨hr⟩
    Nat.card (Classes (fun p : Runs r a b => Primitive p ∧ SelfMirror p))

theorem card_primitive (r a b : ℕ) [NeZero r] :
    Nat.card {p : Runs r a b // Primitive p} = r * M a b r := by
  rw [M, dif_neg (NeZero.ne r)]
  exact indexed_card _ (fun _ h => h) (fun _ t h => primitive_rotate h t)

theorem card_primitive_self (r a b : ℕ) [NeZero r] :
    Nat.card {p : Runs r a b // Primitive p ∧ SelfMirror p} = r * L a b r := by
  rw [L, dif_neg (NeZero.ne r)]
  exact indexed_card _ (fun _ h => h.1)
    (fun _ t h => ⟨primitive_rotate h.1 t, selfMirror_rotate h.2 t⟩)

theorem L_le_M (a b r : ℕ) : L a b r ≤ M a b r := by
  by_cases h : r = 0
  · simp [L, M, h]
  let : NeZero r := ⟨h⟩
  apply Nat.le_of_mul_le_mul_left _ (NeZero.pos r)
  rw [← card_primitive_self, ← card_primitive]
  exact Nat.card_le_card_of_injective (fun x => ⟨x.val,x.property.1⟩)
    (fun _ _ hxy => by have hval := congrArg Subtype.val hxy; exact Subtype.ext hval)

abbrev PrimitiveMarked (r a b : ℕ) [NeZero r] :=
  {w : Marked r a b // Primitive w.val.1}

/-- Forgetting the mark is bijective for primitive reflective tuples. -/
noncomputable def forgetMark (r a b : ℕ) [NeZero r] :
    PrimitiveMarked r a b ≃ {p : Runs r a b // Primitive p ∧ SelfMirror p} := by
  let f (w : PrimitiveMarked r a b) : {p : Runs r a b // Primitive p ∧ SelfMirror p} :=
    ⟨w.val.val.1, w.property, w.val.val.2, w.val.property⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · rintro ⟨⟨⟨p,s⟩, hs⟩, hp⟩ ⟨⟨⟨q,t⟩, ht⟩, hq⟩ he
    have hpq : p = q := congrArg Subtype.val he
    subst q
    exact Subtype.ext (Subtype.ext (Prod.ext rfl (reflection_unique hp hs ht)))
  · rintro ⟨p,hp,s,hs⟩
    exact ⟨⟨⟨(p,s),hs⟩,hp⟩,rfl⟩

theorem card_primitive_marked (r a b : ℕ) [NeZero r] :
    Nat.card (PrimitiveMarked r a b) = r * L a b r := by
  rw [Nat.card_congr (forgetMark r a b), card_primitive_self]

/-- The primitive tuple carries a reflection satisfying the given test. -/
def hasMark (good : Runs r a b → ZMod r → Prop) (p : Runs r a b) : Prop :=
  Primitive p ∧ ∃ s, Reflect p s ∧ good p s

theorem card_primitive_filtered (good : Runs r a b → ZMod r → Prop)
    (hc : ∀ p s t, Reflect p s → good p s → good (rotate p t) (s-t-t)) :
    Nat.card {w : PrimitiveMarked r a b // good w.val.val.1 w.val.val.2} =
      r * Nat.card (Classes (hasMark good)) := by
  let f (w : {w : PrimitiveMarked r a b // good w.val.val.1 w.val.val.2}) :
      {p : Runs r a b // hasMark good p} :=
    ⟨w.val.val.val.1, w.val.property, w.val.val.val.2, w.val.val.property, w.property⟩
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply (forgetMark r a b).injective
      have hval := congrArg Subtype.val h
      exact Subtype.ext hval
    · rintro ⟨p,hp,s,hs,hgood⟩
      exact ⟨⟨⟨⟨(p,s),hs⟩,hp⟩,hgood⟩, rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f hb)]
  apply indexed_card (hasMark good) (fun _ h => h.1)
  rintro p t ⟨hp,s,hs,hgood⟩
  exact ⟨primitive_rotate hp t, s-t-t, reflect_rotate hs t, hc _ _ _ hs hgood⟩

end Run
