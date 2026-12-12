import BeadQuotient
import MirrorFixed

/-! # Axes in a Boolean word

Reversal followed by k steps of left rotation acts on indices by
i ↦ n−1−((i+k) mod n). We count fixed positions directly from this map.
-/

namespace Bead

def axisIndex (n k i : ℕ) : ℕ := n-1-((i+k)%n)

theorem axis_lt {n : ℕ} (hn : 0 < n) (k i : ℕ) : axisIndex n k i < n := by
  unfold axisIndex
  omega

def fixedSlots (n k : ℕ) : ℕ :=
  ∑ i : Fin n, if axisIndex n k i.val = i.val then 1 else 0

def Fixes (w : Word) (k : ℕ) : Prop := w.reverse.rotate k = w

def Axis (w : Word) (h : ℕ) : Prop :=
  ∃ k, Fixes w k ∧ fixedSlots w.length k = h

def Shift (w : Word) (q : ℕ) : Prop := ∃ k, Fixes w k ∧ k%2 = q

def hasMirror (w : Word) : Prop := w ~r w.reverse

theorem mirror_iff (w : Word) : hasMirror w ↔ ∃ k, Fixes w k :=
  List.isRotated_comm

theorem fixes_iff (w : Word) (k : ℕ) :
    Fixes w k ↔ ∀ (i : ℕ) (hi : i < w.length),
      w[axisIndex w.length k i]'(axis_lt (by omega) k i) = w[i] := by
  have he (i : ℕ) (hi : i < w.length) :
      (w.reverse.rotate k)[i]'(by simpa using hi) =
        w[axisIndex w.length k i]'(axis_lt (by omega) k i) := by
    simp only [List.getElem_rotate, List.getElem_reverse, List.length_reverse, axisIndex]
  constructor
  · intro h i hi
    rw [← he i hi]
    unfold Fixes at h
    simp only [h]
  · intro h
    exact List.ext_getElem (by simp) (fun i _ hi => (he i hi).trans (h i hi))

theorem index_val {n : ℕ} [NeZero n] (k : ℕ) (i : ZMod n) :
    ((-1 : ZMod n) - k - i).val = axisIndex n k i.val := by
  have hn := NeZero.pos n
  have hl := Nat.mod_lt (i.val+k) hn
  have ht : (↑(axisIndex n k i.val) : ZMod n) = -1 - k - i := by
    unfold axisIndex
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self,
      Nat.cast_one, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_zmod_val]
    abel
  rw [← ht]
  exact ZMod.val_natCast_of_lt (axis_lt hn _ _)

theorem fixedSlots_eq (n k : ℕ) [NeZero n] :
    fixedSlots n k = Mirror.fixedCount ((-1 : ZMod n) - (k : ZMod n)) := by
  unfold fixedSlots Mirror.fixedCount
  refine Fintype.sum_equiv (slots n) _ _ fun i => ?_
  have hv : (slots n i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  refine if_congr ?_ rfl rfl
  rw [Mirror.fixed_iff, ← (ZMod.val_injective n).eq_iff, index_val, hv]

theorem fixedSlots_even {n : ℕ} (hn : 0 < n) (he : n%2 = 0) (k : ℕ) :
    fixedSlots n k = if k%2 = 1 then 2 else 0 := by
  let _ : NeZero n := ⟨hn.ne'⟩
  have h := index_val k (0 : ZMod n)
  rw [sub_zero, ZMod.val_zero, axisIndex, zero_add] at h
  have hm := Nat.mod_lt k hn
  have hr := Nat.mod_mod_of_dvd k (Nat.dvd_of_mod_eq_zero he)
  rw [fixedSlots_eq, Mirror.fixed_even _ he, h]
  split_ifs <;> omega

theorem fixedSlots_odd {n : ℕ} (ho : n%2 = 1) (k : ℕ) : fixedSlots n k = 1 := by
  let _ : NeZero n := ⟨by omega⟩
  rw [fixedSlots_eq, Mirror.fixed_odd _ ho]

theorem axis_even {w : Word} (hn : 0 < w.length) (he : w.length%2 = 0)
    {q : ℕ} (hq : q ≤ 1) : Axis w (2*q) ↔ Shift w q := by
  apply exists_congr
  intro k
  rw [fixedSlots_even hn he]
  apply and_congr_right
  intro _
  split <;> omega

theorem axis_odd {w : Word} (ho : w.length%2 = 1) : Axis w 1 ↔ hasMirror w := by
  rw [mirror_iff]
  simp only [Axis, fixedSlots_odd ho, and_true]

theorem Fixes.rotate {w : Word} {k : ℕ} (h : Fixes w k) (t : ℕ) :
    Fixes (w.rotate t) (k+2*(t%w.length)) := by
  by_cases he : w = []
  · simp [Fixes,he]
  have ht := Nat.mod_lt t (List.length_pos_of_ne_nil he)
  unfold Fixes
  rw [List.reverse_rotate, List.rotate_rotate,
    show w.length - t%w.length + (k+2*(t%w.length)) =
      w.reverse.length + k + t%w.length by rw [List.length_reverse]; omega,
    ← List.rotate_rotate, ← List.rotate_rotate, List.rotate_length, h, List.rotate_mod]

theorem shift_congr {w v : Word} (rot : w ~r v) (q : ℕ) : Shift w q ↔ Shift v q := by
  have step {u z : Word} (h : u ~r z) (s : Shift u q) : Shift z q := by
    obtain ⟨t,rfl⟩ := h
    obtain ⟨k,hk,hq⟩ := s
    exact ⟨_,hk.rotate t,by omega⟩
  exact ⟨step rot,step rot.symm⟩

theorem parity_unique {w : Word} (hp : Primitive w) (hn : 0 < w.length)
    (he : w.length%2 = 0) {q q' : ℕ} (h : Shift w q) (h' : Shift w q') : q = q' := by
  have step {k j : ℕ} (hk : Fixes w k) (hj : Fixes w j) (hl : k ≤ j) : k%2 = j%2 := by
    have hc : w.rotate ((j-k)%w.length) = w := by
      rw [List.rotate_mod]
      conv_lhs => lhs; rw [← hk]
      rw [List.rotate_rotate, Nat.add_sub_of_le hl, hj]
    have hm := hp _ (Nat.mod_lt _ hn) hc
    have hr := Nat.mod_mod_of_dvd (j-k) (Nat.dvd_of_mod_eq_zero he)
    omega
  obtain ⟨k,hk,rfl⟩ := h
  obtain ⟨j,hj,rfl⟩ := h'
  rcases le_total k j with hle | hle
  · exact step hk hj hle
  · exact (step hj hk hle).symm

end Bead
