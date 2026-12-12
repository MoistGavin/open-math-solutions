import BeadAxis
import BeadReverse
import RunWeighted

/-! # Reflection correspondence

A fixed one-run can be brought to the beginning, a fixed zero-run to the
end. The resulting reversal offset has exactly the parity of that run.
This connects the signed run statistic to the actual number of fixed beads.
-/

namespace Bead

variable {r a b : ℕ} [NeZero r] {p : Run.Runs r a b} {s : ZMod r}

theorem encoded_reverse (p : Run.Runs r a b) :
    (encode p).reverse ~r encode (Run.reverseRuns p) := ⟨_,reverse_bits p⟩

theorem mirror_iff_runs (p : Run.Runs r a b) :
    hasMirror (encode p) ↔ Run.SelfMirror p := by
  have h := encoded_reverse p
  constructor
  · intro e
    obtain ⟨s,hs⟩ := (encode_rotated_iff _ _).mp (List.IsRotated.trans e h)
    exact ⟨s,(Run.reflect_iff_reverse p s).mpr hs⟩
  · rintro ⟨s,hs⟩
    have he := (Run.reflect_iff_reverse p s).mp hs
    exact ((encode_rotated_iff _ _).mpr ⟨s,he⟩).trans h.symm

theorem shift_at_start (hp : Run.Reflect p 0) (h : a%2 = b%2) :
    Shift (encode p) (p.1.len 0 % 2) := by
  have hr := (Run.reflect_iff_reverse p 0).mp hp
  rw [Run.rotate_zero] at hr
  have he := reverse_bits p
  rw [← hr] at he
  have hl := p.1.len_le 0
  have hw := (encode_counts p).2.2.1
  refine ⟨(encode p).length - p.1.len 0,he,?_⟩
  omega

theorem shift_at_end (hp : Run.Reflect p (-1)) : Shift (encode p) (p.2.len (-1) % 2) := by
  have hr := (Run.reflect_iff_reverse p (-1)).mp hp
  have he := reverse_bits_last p
  rw [← hr, Run.rotate_add, neg_add_cancel, Run.rotate_zero] at he
  exact ⟨_,he,rfl⟩

theorem shift_at_one (hp : Run.Reflect p s) (h : a%2 = b%2) {t : ZMod r} (ht : s = t+t) :
    Shift (encode p) (p.1.len t % 2) := by
  have hr := Run.reflect_rotate hp t
  rw [ht,show t+t-t-t = 0 by abel] at hr
  have hs := shift_at_start hr h
  change Shift _ (p.1.len (0+t) % 2) at hs
  rw [zero_add] at hs
  exact (shift_congr (encode_rotate p t) _).mpr hs

theorem shift_at_zero (hp : Run.Reflect p s) {t : ZMod r} (ht : s-1 = t+t) :
    Shift (encode p) (p.2.len t % 2) := by
  have hr := Run.reflect_rotate hp (t+1)
  rw [sub_eq_iff_eq_add.mp ht,show t+t+1-(t+1)-(t+1) = -1 by abel] at hr
  have hs := shift_at_end hr
  change Shift _ (p.2.len (-1+(t+1)) % 2) at hs
  rw [show -1+(t+1) = t by abel] at hs
  exact (shift_congr (encode_rotate p (t+1)) _).mpr hs

theorem some_fixed (s : ZMod r) :
    (∃ t, s = t+t) ∨ (∃ t, s-1 = t+t) := by
  by_contra hn
  push Not at hn
  have ht := Mirror.fixed_pair s
  simp only [Mirror.fixedCount, if_neg (hn.1 _), if_neg (hn.2 _), Finset.sum_const_zero] at ht
  omega

/-- The target weight for a reflection with 2q fixed beads. -/
def sign (q : ℕ) : ℤ := if q = 1 then 2 else -2

theorem shift_of_weight (hp : Run.Reflect p s) (h : a%2 = b%2) {q : ℕ}
    (hq : q ≤ 1) (hw : Mirror.weight p s = sign q) : Shift (encode p) q := by
  have hx := Mirror.odd_le_fixed s p.1.len
  have hy := Mirror.odd_le_fixed (s-1) p.2.len
  have ht := Mirror.fixed_pair s
  rw [Mirror.weight_eq,sign] at hw
  rcases some_fixed s with ⟨t,he⟩ | ⟨t,he⟩
  · have hm : p.1.len t % 2 = q := by
      split at hw
      · have hu := Mirror.uniform_odd (s := s) (v := p.1.len) (by omega) t he
        omega
      · have hu := Mirror.uniform_even (s := s) (v := p.1.len) (by omega) t he
        omega
    rw [← hm]
    exact shift_at_one hp h he
  · have hm : p.2.len t % 2 = q := by
      split at hw
      · have hu := Mirror.uniform_odd (s := s-1) (v := p.2.len) (by omega) t he
        omega
      · have hu := Mirror.uniform_even (s := s-1) (v := p.2.len) (by omega) t he
        omega
    rw [← hm]
    exact shift_at_zero hp he

theorem encoded_axis (hp : Run.Primitive p) (h : a%2 = b%2) {q : ℕ}
    (hq : q ≤ 1) :
    Axis (encode p) (2*q) ↔ ∃ s, Run.Reflect p s ∧ Mirror.weight p s = sign q := by
  have hn := List.length_pos_of_ne_nil (encode_normal p).nonempty
  have he : (encode p).length%2 = 0 := by rw [(encode_counts p).2.2.1]; omega
  rw [axis_even hn he hq]
  constructor
  · intro hv
    have hm : hasMirror (encode p) := by
      obtain ⟨k,hk,_⟩ := hv
      exact (mirror_iff _).mpr ⟨k,hk⟩
    obtain ⟨s,hs⟩ := (mirror_iff_runs p).mp hm
    refine ⟨s,hs,?_⟩
    obtain ⟨t,ht,hw⟩ : ∃ t, t ≤ 1 ∧ Mirror.weight p s = sign t := by
      rcases Mirror.weight_even hs h with heq | heq
      · exact ⟨1,le_rfl,heq⟩
      · exact ⟨0,by decide,heq⟩
    have hu := parity_unique ((primitive_iff p).mpr hp) hn he hv (shift_of_weight hs h ht hw)
    rw [hu,hw]
  · rintro ⟨s,hs,hw⟩
    exact shift_of_weight hs h hq hw

end Bead
