import BeadQuotient
import BeadReverse
import RunPairs

/-!
# Distinct mirror pairs of Boolean necklaces

The map on a necklace reverses its Boolean list. It intertwines with run
reversal under the necklace equivalence. Direct image under this equivalence
identifies unordered pairs, viewed as two-element sets of rotation classes.
-/

namespace Bead

private theorem jumps_reversed (x y : Bool) (w : Word) :
    jumps x (w ++ [y]) = jumps y (w.reverse ++ [x]) := by
  induction w generalizing x with
  | nil => simp [jumps, eq_comm]
  | cons c w ih =>
    rw [List.cons_append, jumps, ih c, List.reverse_cons,
      jumps_append y (w.reverse ++ [c]), List.getLast?_concat]
    simp only [Option.getD_some, jumps, Nat.add_zero]
    rw [Nat.add_comm, if_congr (eq_comm (a := c) (b := x)) rfl rfl]

theorem changes_reversed (w : Word) : changes w.reverse = changes w := by
  cases w with
  | nil => rfl
  | cons c w =>
    have hs : changes (c :: w) = changes (w ++ [c]) := changes_swap [c] w
    rw [hs, List.reverse_cons, changes, changes, List.getLast?_concat, List.getLast?_concat]
    exact (jumps_reversed c c w).symm

private theorem primitive_reversed {w : Word} (h : Primitive w) : Primitive w.reverse := by
  by_contra h'
  obtain ⟨u,v,hu,hv,he,hf⟩ := (proper_cut _).mp h'
  apply (proper_cut _).mpr _ h
  refine ⟨v.reverse,u.reverse,mt List.reverse_eq_nil_iff.mp hv,
    mt List.reverse_eq_nil_iff.mp hu,?_,?_⟩
  · simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse he
  · simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse hf

variable {a b r : ℕ}

theorem Valid.reversed {w : Word} (h : Valid a b r w) : Valid a b r w.reverse :=
  ⟨List.count_reverse.trans h.ones, List.count_reverse.trans h.zeros,
    (changes_reversed _).trans h.changes_eq, primitive_reversed h.primitive⟩

def mirror : Necklace a b r → Necklace a b r :=
  Quotient.map (fun w => ⟨w.val.reverse, w.property.reversed⟩)
    (fun _ _ h => List.IsRotated.reverse h)

theorem mirror_image (w : Word) (hw : Valid a b r w) :
    mirror (Quotient.mk (wordSetoid (Valid a b r)) ⟨w,hw⟩) =
      Quotient.mk _ ⟨w.reverse,hw.reversed⟩ := rfl

theorem mirror_involution (c : Necklace a b r) : mirror (mirror c) = c := by
  refine Quotient.inductionOn c ?_
  intro w
  apply Quotient.sound
  change w.val.reverse.reverse ~r w.val
  rw [List.reverse_reverse]

/-- A set of two distinct rotation classes interchanged by Boolean reversal. -/
abbrev MirrorPair (a b r : ℕ) :=
  {S : Set (Necklace a b r) // ∃ c, mirror c ≠ c ∧ S = {c, mirror c}}

variable [NeZero r]

theorem mirror_equiv (ha : 0 < a) (hb : 0 < b) (c : Run.Necklace r a b) :
    mirror (necklaceEquiv ha hb c) = necklaceEquiv ha hb (Run.mirror c) := by
  refine Quotient.inductionOn c ?_
  intro p
  apply Quotient.sound
  exact ⟨(bits (blocks p.val)).length - p.val.1.len 0, reverse_bits p.val⟩

/-- Transport unordered pairs by applying the run encoding to both elements. -/
noncomputable def pairEquiv (ha : 0 < a) (hb : 0 < b) :
    Run.MirrorPair r a b ≃ MirrorPair a b r := by
  let e := necklaceEquiv (r := r) ha hb
  have he (c : Run.Necklace r a b) : mirror (e c) = e (Run.mirror c) :=
    mirror_equiv ha hb c
  let f : Run.MirrorPair r a b → MirrorPair a b r := fun p =>
    ⟨e '' p.val, by
      obtain ⟨x,hx⟩ := p.property
      refine ⟨e x.val,?_,?_⟩
      · rw [he]
        exact fun h => x.property (e.injective h)
      · rw [hx, Set.image_pair, he]⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro p q hpq
    exact Subtype.ext ((Set.image_injective.mpr e.injective) (congrArg Subtype.val hpq))
  · rintro ⟨_,x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    have hy : Run.mirror y ≠ y := by
      rw [he] at hx
      exact mt (congrArg e) hx
    refine ⟨Run.pairOf ⟨y,hy⟩, Subtype.ext ?_⟩
    change e '' {y,Run.mirror y} = {e y,mirror (e y)}
    rw [Set.image_pair, he]

theorem card_pairs (ha : 0 < a) (hb : 0 < b) :
    Nat.card (MirrorPair a b r) = Run.pairs a b r := by
  rw [← Nat.card_congr (pairEquiv (r := r) ha hb), Run.pairs, dif_neg (NeZero.ne r)]

end Bead
