/-
Executable longest run of unit gaps in a prefix of A403092.
-/
import HiccupRecords

set_option autoImplicit false
namespace Hiccup

/-- A finite test used only for the first 70 prefix lengths. -/
def finiteRun (n k : ℕ) : Prop :=
  ∃ i : Fin (n+2), 1 ≤ i.val ∧ i.val+k ≤ n+1 ∧
    ∀ u : Fin k, a (i.val+u.val+1) = a (i.val+u.val)+1

instance (n k : ℕ) : Decidable (finiteRun n k) := by
  unfold finiteRun
  infer_instance

def finiteLongest (n : ℕ) := Nat.findGreatest (finiteRun n) n

theorem finiteLongest_eq (n : ℕ) : finiteLongest n = longest n := by
  classical
  unfold finiteLongest longest
  apply le_antisymm
  · apply Nat.findGreatest_mono_left
    rintro k ⟨i,lo,hi,run⟩
    exact ⟨i.val,lo,hi,fun u hu => run ⟨u,hu⟩⟩
  · apply Nat.findGreatest_mono_left
    rintro k ⟨i,lo,hi,run⟩
    exact ⟨⟨i,by omega⟩,lo,hi,fun u => run u.val u.isLt⟩

/-- Number of unit gaps in the longest consecutive run among the first n gaps. -/
def longestAt (n : ℕ) :=
  if n < 70 then finiteLongest n else
  let e := bracket (n+1)
  let d := pickD (n+1) e.1 e.2
  let z := anchorAt e.1 e.2 d
  let r := remaining e.2 d
  let j := d-8
  updated (recordAt e.2 d) (nextR r j) (nextJ r j) (n+1-(z+2))

variable {n z r j m : ℕ}

theorem Round.longest_at (h : Round z r j) (hj : 1≤j) (rec : Record z r j m)
    (lo : z+2 ≤ n+1) (hi : n+1 < nextZ z r j+2) :
    updated m (nextR r j) (nextJ r j) (n+1-(z+2)) = longest n := by
  have h2 : 2≤nextJ r j := by
    have := h.sum
    unfold nextJ
    split <;> omega
  have bound := strict hi
  rw [h.next.event.after] at bound
  exact (h.next.prefix h2 rec.covered h.event.after (by omega) rec.attained
    (show n+1=z+2+(n+1-(z+2)) by omega) bound.le).symm

/-- Every prefix, including the empty one. The first n gaps end at term n+1. -/
theorem longestAt_eq (n : ℕ) : longestAt n = longest n := by
  rw [longestAt]
  split
  · exact finiteLongest_eq n
  · have hb := bracket_spec (n:=n+1) (by omega)
    obtain ⟨align,lo,hi⟩ := pickD_spec hb
    have prior := record_inside hb.1 (bracket_record (n+1)) align.lower align.upper
    have hl := align.lower
    unfold firstD at hl
    exact align.round.longest_at (by omega) prior lo hi

end Hiccup
