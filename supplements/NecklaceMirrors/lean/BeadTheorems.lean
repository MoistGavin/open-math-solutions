import BeadCounts
import MirrorUnsigned
import RunExample

/-! # Two halving laws for binary necklaces

Here all counts refer to Boolean lists up to rotation.  The parameter r
records half the number of cyclic changes. The two axial classes use the
number of bead positions fixed by a reflection, either zero or two.
-/

namespace Bead

variable {a b r : ℕ}

theorem mirror_counts (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Run.H a b r / (r : ℤ) = ↑(Nat.card (Reflective a b r)) ∧
    (Run.P a b r - Run.H a b r) / (2 * (r : ℤ)) = ↑(Nat.card (MirrorPair a b r)) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_reflective (hr.trans_le ha) (hr.trans_le hb), card_pairs (hr.trans_le ha) (hr.trans_le hb)]
  exact Run.mirror_counts hr ha hb

theorem mirror_partition (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Nat.card (Necklace a b r) =
      Nat.card (Reflective a b r) + 2 * Nat.card (MirrorPair a b r) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  rw [card_necklace ha' hb', card_reflective ha' hb', card_pairs ha' hb']
  exact Run.mirror_partition a b r

theorem halving (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (Nat.card (Axial (2*a) (2*b) (2*r) 2) : ℤ) - Nat.card (Axial (2*a) (2*b) (2*r) 0) =
    (r : ℤ) * Nat.card (Necklace a b r) + Mirror.epsilon a b r * Nat.card (Reflective a b r) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_necklace (hr.trans_le ha) (hr.trans_le hb),
    card_reflective (hr.trans_le ha) (hr.trans_le hb),
    card_bead (by omega) (by omega) (by omega), card_gap (by omega) (by omega) (by omega)]
  exact Run.halving hr ha hb

theorem unsigned_halving (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Nat.card (Reflective (2*a) (2*b) (2*r)) +
      Mirror.correction a b r * Nat.card (Reflective a b r) =
        (a+b-r) * Nat.card (Necklace a b r) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_necklace (hr.trans_le ha) (hr.trans_le hb),
    card_reflective (a := 2*a) (b := 2*b) (by omega) (by omega),
    card_reflective (hr.trans_le ha) (hr.trans_le hb)]
  exact Run.unsigned_halving hr ha hb

theorem axis_formulas (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    2 * (Nat.card (Axial (2*a) (2*b) (2*r) 2) : ℤ) =
      ((a : ℤ) + b) * Nat.card (Necklace a b r) +
        (Mirror.epsilon a b r - Mirror.correction a b r) * Nat.card (Reflective a b r) ∧
    2 * (Nat.card (Axial (2*a) (2*b) (2*r) 0) : ℤ) =
      ((a : ℤ) + b - 2*r) * Nat.card (Necklace a b r) -
        (Mirror.epsilon a b r + Mirror.correction a b r) * Nat.card (Reflective a b r) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_necklace (hr.trans_le ha) (hr.trans_le hb),
    card_reflective (hr.trans_le ha) (hr.trans_le hb),
    card_bead (by omega) (by omega) (by omega), card_gap (by omega) (by omega) (by omega)]
  exact Run.axis_formulas hr ha hb

theorem lower_bound (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (r-1) * Nat.card (Necklace a b r) + Nat.card (Axial (2*a) (2*b) (2*r) 0) ≤
      Nat.card (Axial (2*a) (2*b) (2*r) 2) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_necklace (hr.trans_le ha) (hr.trans_le hb),
    card_bead (by omega) (by omega) (by omega), card_gap (by omega) (by omega) (by omega)]
  exact Run.lower_bound hr ha hb

theorem dominance (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Nat.card (Axial (2*a) (2*b) (2*r) 0) ≤ Nat.card (Axial (2*a) (2*b) (2*r) 2) :=
  le_trans (Nat.le_add_left _ _) (lower_bound hr ha hb)

theorem tie_iff (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    Nat.card (Axial (2*a) (2*b) (2*r) 2) = Nat.card (Axial (2*a) (2*b) (2*r) 0) ↔
      (a = r ∧ b = r) ∨ (r = 1 ∧ a%2 = 1 ∧ b%2 = 1) := by
  let _ : NeZero r := ⟨hr.ne'⟩
  rw [card_bead (by omega) (by omega) (by omega), card_gap (by omega) (by omega) (by omega)]
  exact Run.tie_iff hr ha hb

theorem tie_one_counts (ha : a%2 = 1) (hb : b%2 = 1) :
    Nat.card (Axial (2*a) (2*b) 2 2) = (a+b-2)/2 ∧
    Nat.card (Axial (2*a) (2*b) 2 0) = (a+b-2)/2 := by
  rw [card_bead (by omega) (by omega) (by omega), card_gap (by omega) (by omega) (by omega)]
  exact Run.tie_one_counts ha hb

theorem example_counts :
    Nat.card (Necklace 8 8 4) = 304 ∧ Nat.card (Reflective 8 8 4) = 24 ∧
    Nat.card (MirrorPair 8 8 4) = 140 ∧ Nat.card (Axial 8 8 4 2) = 16 ∧
    Nat.card (Axial 8 8 4 0) = 8 := by
  rw [card_necklace (by decide) (by decide), card_reflective (by decide) (by decide),
    card_pairs (by decide) (by decide), card_bead (by decide) (by decide) (by decide),
    card_gap (by decide) (by decide) (by decide)]
  exact Run.example_counts

end Bead
