/-
Exact longest run at each generation boundary of OEIS A403092.
Within an era the first clock gives the largest clock contribution,
and the initial decreasing-tail spacing grows by one per generation.
-/
import HiccupRunPrefix

set_option autoImplicit false
namespace Hiccup

/-- Record attained by the time we step over the last omission of a generation. -/
def recordAt (q d : ℕ) := max (if q=7 then 10 else q+4) (d-2)

structure Record (z r j m : ℕ) : Prop where
  covered : Dense 1 (nextZ z r j) (m+1)
  attained : m ≤ longest (z+1)

variable {n s q d z r j m : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
private theorem seed_cover : Dense 1 69 (10+1) := by
  have small : ∀ i : Fin 70, ∃ b : Fin 12, i.val+b.val ∉ history 81 := by decide +kernel
  intro i _ h
  obtain ⟨b,hb⟩ := small ⟨i,by omega⟩
  change i+b.val ∉ history 81 at hb
  exact ⟨i+b.val,fun e => hb ((mem_iff_hit (by omega)).mpr e),by omega,by omega⟩

theorem first_record : Record 69 7 1 10 := by
  refine ⟨first_round.complete seed_cover,?_⟩
  have span : Span 69 (10+2) := first_round.clock
  apply span.run
  rw [show 69+1+1=69+2 by decide,first_round.event.after]
  decide

theorem Round.extend_record (h : Round z r j) (old : Record z r j m)
    (hj : 2 ≤ nextJ r j) :
    Record (nextZ z r j) (nextR r j) (nextJ r j)
      (max (max m (nextR r j+3)) (nextJ r j+6)) := by
  refine ⟨h.next.complete old.covered,?_⟩
  have inc' := nextZ_grows z r j
  have prev := le_trans old.attained (longest_mono (Nat.add_le_add_right inc'.le 1))
  have tail := h.next.tail.large hj
  rw [show nextJ r j+8=nextJ r j+6+2 by omega] at tail
  have clock : Span (nextZ z r j) (nextR r j+3+2) := h.next.clock
  have e := h.next.event.after
  unfold nextZ at e
  have len : nextJ r j+8 ≤ extent (nextJ r j) := by
    obtain ⟨k,hk⟩ : ∃ k, nextJ r j=k+2 := ⟨nextJ r j-2,by omega⟩
    rw [hk,extent]
    omega
  apply max_le (max_le prev (clock.run ?_)) (tail.run ?_)
  all_goals
    rw [h.next.event.after]
    unfold nextZ
    omega

def RecordAt (s q d : ℕ) :=
  Record (anchorAt s q d) (remaining q d) (d-8) (recordAt q d)

theorem record_step (h : Aligned s q d (anchorAt s q d))
    (rec : RecordAt s q d) (hd : d<lastD q) : RecordAt s q (d+1) := by
  have hl := h.lower
  have hq := h.large
  unfold firstD at hl
  have hr : 0 < remaining q d := by unfold remaining; omega
  have r' : nextR (remaining q d) (d-8) = remaining q (d+1) := by
    rw [nextR,if_neg (by omega)]
    unfold remaining
    omega
  have j' : nextJ (remaining q d) (d-8) = d+1-8 := by rw [nextJ,if_neg (by omega)]; omega
  have e := h.round.extend_record rec (by rw [j']; omega)
  rw [r',j'] at e
  unfold RecordAt
  rw [(h.successor hd).location]
  have eq : max (max (recordAt q d) (remaining q (d+1)+3)) (d+1-8+6)
      = recordAt q (d+1) := by
    unfold recordAt remaining lastD
    split <;> omega
  rw [eq] at e
  exact e

theorem record_inside (h : Era s q) (rec : RecordAt s q (firstD q))
    (hl : firstD q ≤ d) (hr : d ≤ lastD q) : RecordAt s q d := by
  induction d,hl using Nat.le_induction with
  | base => exact rec
  | succ d lo ih =>
    exact record_step (h.inside lo (by omega)) (ih (by omega)) (by omega)

theorem record_next (h : Era s q) (rec : RecordAt s q (firstD q)) :
    RecordAt (s+1) (2*q) (firstD (2*q)) := by
  have hq := h.final.large
  have rec' := record_inside h rec h.final.lower h.final.upper
  have f : firstD (2*q) = 2*q+1 := by unfold firstD; omega
  have r0 : remaining q (lastD q) = 0 := Nat.sub_self _
  have r' : nextR (remaining q (lastD q)) (lastD q-8) = remaining (2*q) (firstD (2*q)) := by
    rw [nextR,if_pos r0,f]
    unfold remaining lastD
    omega
  have j' : nextJ (remaining q (lastD q)) (lastD q-8) = firstD (2*q)-8 := by
    rw [nextJ,if_pos r0,f]
    unfold lastD
    omega
  have e := h.final.round.extend_record rec' (by rw [j',f]; omega)
  rw [r',j'] at e
  unfold RecordAt
  rw [h.final.merger.location]
  have eq : max (max (recordAt q (lastD q)) (remaining (2*q) (firstD (2*q))+3))
      (firstD (2*q)-8+6) = recordAt (2*q) (firstD (2*q)) := by
    rw [f]
    unfold recordAt remaining lastD
    split_ifs <;> omega
  rw [eq] at e
  exact e

theorem walk_record (fuel n : ℕ) (h : Era s q) (rec : RecordAt s q (firstD q)) :
    let e := walk n fuel s q
    RecordAt e.1 e.2 (firstD e.2) := by
  induction fuel generalizing s q with
  | zero => exact rec
  | succ fuel ih =>
    rw [walk]
    split
    · exact ih h.next (record_next h rec)
    · exact rec

theorem bracket_record (n : ℕ) :
    RecordAt (bracket n).1 (bracket n).2 (firstD (bracket n).2) := by
  exact walk_record _ n first_era first_record

end Hiccup
