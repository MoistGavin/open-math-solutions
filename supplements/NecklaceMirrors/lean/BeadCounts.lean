import BeadTransport
import BeadPairs

/-! # Counting Boolean necklaces of each reflection type

The classes below are quotients of Boolean words, with reflection detected
by reversing the word and counting fixed bead positions. -/

namespace Bead

abbrev Reflective (a b r : ℕ) := Classes (fun w => Valid a b r w ∧ hasMirror w)

abbrev Axial (a b r h : ℕ) := Classes (fun w => Valid a b r w ∧ Axis w h)

variable {a b r : ℕ}

theorem mirror_congr {u v : Word} (rot : u ~r v) (h : hasMirror u) : hasMirror v :=
  rot.symm.trans (List.IsRotated.trans h rot.reverse)

theorem valid_length {w : Word} (h : Valid a b r w) : w.length = a+b := by
  rw [length_word, h.ones, h.zeros]

theorem axis_rotate {u v : Word} (rot : u ~r v) {h : ℕ} (ha : Axis u h) : Axis v h := by
  obtain ⟨k,rfl⟩ := rot
  obtain ⟨j,hj,hf⟩ := ha
  refine ⟨_,hj.rotate k,?_⟩
  rw [List.length_rotate, ← hf]
  by_cases hn : u.length = 0
  · rw [hn]
    exact Fintype.sum_congr _ _ (fun i : Fin 0 => Fin.elim0 i)
  rcases Nat.mod_two_eq_zero_or_one u.length with he | ho
  · rw [fixedSlots_even (Nat.pos_of_ne_zero hn) he, fixedSlots_even (Nat.pos_of_ne_zero hn) he]
    split_ifs <;> omega
  · rw [fixedSlots_odd ho, fixedSlots_odd ho]

variable [NeZero r]

noncomputable def reflectiveEquiv (ha : 0 < a) (hb : 0 < b) :
    Run.Reflective r a b ≃ Reflective a b r :=
  classesEquiv ha hb (fun p => Run.Primitive p ∧ Run.SelfMirror p)
    (fun w => Valid a b r w ∧ hasMirror w) (fun _ h => h.1)
    (fun _ _ rot h => ⟨h.1.rotate rot,mirror_congr rot h.2⟩)
    (fun p => and_congr (valid_encode p).symm (mirror_iff_runs p).symm)

noncomputable def axisEquiv (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2)
    {q : ℕ} (hq : q ≤ 1) :
    Run.Classes (Run.hasMark (fun (p : Run.Runs r a b) s => Mirror.weight p s = sign q)) ≃
      Axial a b r (2*q) :=
  classesEquiv ha hb _ (fun w => Valid a b r w ∧ Axis w (2*q)) (fun _ h => h.1)
    (fun _ _ rot h => ⟨h.1.rotate rot,axis_rotate rot h.2⟩) (by
      intro p
      constructor
      · rintro ⟨hp,hm⟩
        exact ⟨(valid_encode p).mpr hp,(encoded_axis hp hab hq).mpr hm⟩
      · rintro ⟨hv,hm⟩
        have hp := (valid_encode p).mp hv
        exact ⟨hp,(encoded_axis hp hab hq).mp hm⟩)

theorem card_reflective (ha : 0 < a) (hb : 0 < b) :
    Nat.card (Reflective a b r) = Run.L a b r := by
  rw [← Nat.card_congr (reflectiveEquiv (r := r) ha hb), Run.L, dif_neg (NeZero.ne r)]

theorem card_axis (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2) {q : ℕ} (hq : q ≤ 1) :
    Nat.card (Axial a b r (2*q)) = Run.ofWeight (sign q) a b r := by
  rw [← Nat.card_congr (axisEquiv (r := r) ha hb hab hq), Run.ofWeight, dif_neg (NeZero.ne r)]

theorem card_bead (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2) :
    Nat.card (Axial a b r 2) = Run.bead a b r :=
  card_axis ha hb hab (q := 1) le_rfl

theorem card_gap (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2) :
    Nat.card (Axial a b r 0) = Run.gap a b r :=
  card_axis ha hb hab (q := 0) (by decide)

theorem card_odd (ha : 0 < a) (hb : 0 < b) (hab : a%2 ≠ b%2) :
    Nat.card (Axial a b r 1) = Run.L a b r := by
  have h : (fun w => Valid a b r w ∧ Axis w 1) =
      (fun w => Valid a b r w ∧ hasMirror w) := by
    funext w
    apply propext
    apply and_congr_right
    intro hw
    exact axis_odd (by rw [valid_length hw]; omega)
  unfold Axial
  rw [h]
  exact card_reflective ha hb

theorem finite_necklace (ha : 0 < a) (hb : 0 < b) : Finite (Necklace a b r) :=
  Finite.of_equiv _ (necklaceEquiv ha hb)

theorem finite_reflective (ha : 0 < a) (hb : 0 < b) : Finite (Reflective a b r) :=
  Finite.of_equiv _ (reflectiveEquiv ha hb)

theorem finite_axial (ha : 0 < a) (hb : 0 < b) (hab : a%2 = b%2) {q : ℕ} (hq : q ≤ 1) :
    Finite (Axial a b r (2*q)) :=
  Finite.of_equiv _ (axisEquiv ha hb hab hq)

theorem finite_pairs (ha : 0 < a) (hb : 0 < b) : Finite (MirrorPair a b r) :=
  Finite.of_equiv _ (pairEquiv ha hb)

end Bead
