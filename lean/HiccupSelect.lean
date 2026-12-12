/-
Locate the generation containing a term of OEIS A403092.
An era search doubles q, then binary search selects a generation.
-/
import HiccupEras
import Mathlib.Data.Nat.Log

set_option autoImplicit false
namespace Hiccup

/-- Bisect an interval retaining a true left endpoint and a false right endpoint. -/
def cut (p : ℕ → Prop) [DecidablePred p] (lo hi : ℕ) : ℕ :=
  if lo+1 < hi then
    let m := (lo+hi)/2
    if p m then cut p m hi else cut p lo m
  else lo
termination_by hi-lo
decreasing_by all_goals omega

theorem cut_spec (p : ℕ → Prop) [DecidablePred p] (lo hi : ℕ)
    (h : lo < hi) (left : p lo) (right : ¬p hi) :
    let k := cut p lo hi
    lo ≤ k ∧ k < hi ∧ p k ∧ ¬p (k+1) := by
  generalize hw : hi-lo=w
  induction w using Nat.strong_induction_on generalizing lo hi with
  | h w ih =>
    rw [cut]
    split
    · dsimp only
      split
      · rename_i hp
        obtain ⟨l,r,t,f⟩ := ih (hi-(lo+hi)/2) (by omega) ((lo+hi)/2) hi
          (by omega) hp right rfl
        exact ⟨by omega,r,t,f⟩
      · rename_i hp
        obtain ⟨l,r,t,f⟩ := ih ((lo+hi)/2-lo) (by omega) lo ((lo+hi)/2)
          (by omega) left hp rfl
        exact ⟨l,by omega,t,f⟩
    · exact ⟨le_rfl,h,left,by rw [show lo+1=hi by omega]; exact right⟩

def eraZ (s q : ℕ) := anchorAt s q (firstD q)

def walk (n : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0,s,q => (s,q)
  | fuel+1,s,q =>
    if eraZ (s+1) (2*q)+2 ≤ n then walk n fuel (s+1) (2*q) else (s,q)

def bracket (n : ℕ) := walk n (Nat.log 2 n + 1) 0 7

def Contains (n s q : ℕ) : Prop :=
  Era s q ∧ eraZ s q + 2 ≤ n ∧ n < eraZ (s+1) (2*q) + 2

variable {n s q : ℕ}

theorem walk_spec (fuel : ℕ) (h : Era s q) (start : eraZ s q + 2 ≤ n)
    (hf : n < 2^fuel * q) :
    let t := walk n fuel s q
    Contains n t.1 t.2 := by
  induction fuel generalizing s q with
  | zero =>
    rw [walk]
    have hh : q ≤ eraZ (s+1) (2*q) := h.lower_next
    rw [pow_zero,one_mul] at hf
    exact ⟨h,start,by dsimp only; omega⟩
  | succ fuel ih =>
    rw [walk]
    split
    · rename_i hi
      rw [pow_succ,Nat.mul_assoc] at hf
      exact ih h.next hi hf
    · rename_i hi
      exact ⟨h,start,lt_of_not_ge hi⟩

theorem bracket_spec (hn : 71 ≤ n) : Contains n (bracket n).1 (bracket n).2 := by
  unfold bracket
  have hf := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  exact walk_spec _ first_era (by simpa only [show eraZ 0 7=69 by decide] using hn) (by omega)

def marker (s q d : ℕ) :=
  if d ≤ lastD q then anchorAt s q d else eraZ (s+1) (2*q)

def pickD (n s q : ℕ) :=
  cut (fun d => marker s q d + 2 ≤ n) (firstD q) (lastD q+1)

theorem pickD_spec (h : Contains n s q) :
    let d := pickD n s q
    let z := anchorAt s q d
    Aligned s q d z ∧ z+2 ≤ n ∧ n < nextZ z (remaining q d) (d-8) + 2 := by
  have hq := h.1.final.large
  have hle : firstD q ≤ lastD q := by unfold firstD lastD; omega
  obtain ⟨lo,hi,left,right⟩ := cut_spec (fun d => marker s q d + 2 ≤ n)
    (firstD q) (lastD q+1) (by omega)
    (by rw [marker,if_pos hle]; exact h.2.1)
    (by rw [marker,if_neg (by omega)]; exact not_le.mpr h.2.2)
  let d := pickD n s q
  change firstD q ≤ d at lo
  change d < lastD q+1 at hi
  change marker s q d + 2 ≤ n at left
  change ¬marker s q (d+1) + 2 ≤ n at right
  have hh := h.1.inside lo (Nat.le_of_lt_succ hi)
  rw [marker,if_pos (Nat.le_of_lt_succ hi)] at left
  refine ⟨hh,left,?_⟩
  change n < nextZ (anchorAt s q d) (remaining q d) (d-8) + 2
  replace right := lt_of_not_ge right
  rw [marker] at right
  split at right
  · rename_i ht
    rw [(hh.successor ht).location] at right
    exact right
  · have hd : d=lastD q := by omega
    rw [eraZ,h.1.final.merger.location] at right
    rw [hd]
    exact right

/-- Starting hole z, countdown r and tail index j for the queried term. -/
def generation (n : ℕ) : ℕ × ℕ × ℕ :=
  let e := bracket n
  let d := pickD n e.1 e.2
  (anchorAt e.1 e.2 d, remaining e.2 d, d-8)

theorem generation_spec (hn : 71 ≤ n) :
    let g := generation n
    Round g.1 g.2.1 g.2.2 ∧ g.1+2 ≤ n ∧ n < nextZ g.1 g.2.1 g.2.2+2 := by
  obtain ⟨align,lo,hi⟩ := pickD_spec (bracket_spec hn)
  exact ⟨align.round,lo,hi⟩

end Hiccup
