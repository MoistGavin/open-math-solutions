/-
Exactly two transitions suffice for every generation of A403092.
The starting point is derived by direct evaluation of the defining rule.
-/
import HiccupBlocks

set_option autoImplicit false
namespace Hiccup

def nextZ (z r j : ℕ) := z+(r+5)+extent j
def nextR (r j : ℕ) := if r=0 then j+7 else r-1
def nextJ (r j : ℕ) := if r=0 then j-1 else j+1
def cap (r j : ℕ) := j+70+(if r=0 then 0 else 1)

/-- At z the hole spacings are r+5 followed by the tail indexed by j.
The end of this list is the next generation's initial hole. -/
structure Round (z r j : ℕ) : Prop where
  lower : 5 ≤ z
  sum : 8 ≤ r+j
  small : r ≤ j+8
  anc : Anchor z (z+2)
  clock : Span z (r+5)
  tail : Tail (z+(r+5)) j
  event : Event (z+2) (nextZ z r j)
  covered : Dense 1 z (cap r j)

variable {z r j : ℕ}

theorem nextZ_grows (z r j : ℕ) : z < nextZ z r j := by
  unfold nextZ
  omega

theorem Round.shift (h : Round z r j) :
    let w := nextZ z r j
    let s := nextR r j
    let i := nextJ r j
    Span w (s+5) ∧ Tail (w+(s+5)) i ∧ Event (w+2) (nextZ w s i) := by
  have ev := h.event
  have hit : Hit (nextZ z r j + 1) := ⟨z+2,by omega,ev.after⟩
  cases r with
  | zero =>
    have h8 := h.sum
    obtain ⟨k,hk⟩ : ∃ k, j=k+2 := ⟨j-2,by omega⟩
    subst j
    have g := h.clock.join h.tail.1 h.anc ev (by omega) (by omega)
    rw [show z+5+(k+10)-(z+2)+1=nextR 0 (k+2)+5 by simp [nextR]; omega] at g
    have anc := h.tail.1.anchor (by omega) (by omega)
    have hit' : Hit (z+5+(k+10)+extent k+1) := by
      unfold nextZ at hit
      rw [extent,← Nat.add_assoc] at hit
      exact hit
    have target := h.tail.2.next anc g.2 hit'
    rw [show z+(0+5)+(k+10)+extent k=nextZ z 0 (k+2) by
        unfold nextZ; rw [extent,Nat.add_assoc]] at target
    exact ⟨g.1,target⟩
  | succ r =>
    have g := h.clock.copy h.anc ev (by omega) (by omega)
    rw [show z+(r+1+5)-(z+2)+1=nextR (r+1) j+5 by simp [nextR]; omega] at g
    have target := h.tail.next (h.clock.anchor h.lower (by omega)) g.2 hit
    exact ⟨g.1,target⟩

theorem Round.next (h : Round z r j) :
    Round (nextZ z r j) (nextR r j) (nextJ r j) := by
  have hz := h.lower
  have hsum := h.sum
  have hr := h.small
  have hg := nextZ_grows z r j
  obtain ⟨s,t,e⟩ := h.shift
  refine ⟨by omega, ?_, ?_, ⟨by omega,h.tail.endpoints.1,h.tail.endpoints.2.1,.inl rfl⟩,
    s,t,e,?_⟩
  · unfold nextR nextJ
    split <;> omega
  · unfold nextR nextJ
    split <;> omega
  · have incl : cap r j ≤ cap (nextR r j) (nextJ r j) := by
      cases r with
      | zero => simp [cap,nextR,nextJ]; omega
      | succ r =>
        cases r <;> simp [cap,nextR,nextJ]
    have wide : j+13 ≤ cap (nextR r j) (nextJ r j) := by
      unfold cap nextJ
      split_ifs <;> omega
    exact ((h.covered.weaken incl).concat (h.clock.dense (by omega))).concat
      (h.tail.dense.weaken (by omega))

private theorem seedSpan (x d : ℕ) (hx : x+d ≤ 93)
    (h : x ∉ history 93 ∧ x+d ∉ history 93 ∧
      ∀ i : Fin d, 0 < i.val → x+i.val ∈ history 93) :
    Span x d := by
  refine ⟨fun e => h.1 ((mem_iff_hit (by omega)).mpr e),
    fun e => h.2.1 ((mem_iff_hit (by omega)).mpr e),?_⟩
  intro k hk hk'
  have hmem := h.2.2 ⟨k-x,by omega⟩ (by simp; omega)
  simpa [Nat.add_sub_of_le (show x ≤ k by omega)] using
    (mem_iff_hit (by dsimp; omega)).mp hmem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1000000 in
theorem first_round : Round 69 7 1 := by
  have s : Span 69 12 := seedSpan 69 12 (by decide) (by decide +kernel)
  have t : Tail (69+(7+5)) 1 :=
    ⟨seedSpan 81 5 (by decide) (by decide +kernel),
     seedSpan 86 4 (by decide) (by decide +kernel),
     seedSpan 90 3 (by decide) (by decide +kernel)⟩
  refine ⟨by decide,by decide,by decide,⟨by decide,?_,?_,.inl rfl⟩,s,t,
    ⟨t.endpoints.2.2,by decide +kernel⟩,?_⟩
  · exact (mem_iff_hit (n:=93) (by decide)).mp (by decide +kernel)
  · exact (mem_iff_hit (n:=93) (by decide)).mp (by decide +kernel)
  · intro i _ hi
    exact ⟨69,s.first,hi,by unfold cap; omega⟩

end Hiccup
