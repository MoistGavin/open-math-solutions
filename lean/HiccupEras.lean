/-
Closed-form locations of the generations of A403092.
In era s the parameter q is 7 times 2^s. A generation is indexed by d=j+8.
-/
import HiccupRounds

set_option autoImplicit false
namespace Hiccup

def firstD (q : ℕ) := max 9 (q+1)
def lastD (q : ℕ) := 2*q+2
def remaining (q d : ℕ) := lastD q - d

def gross (q d : ℕ) := 2*d^3 + 3*d^2 + 32*q^2 + 192*q
def cost (s r d : ℕ) := 3*(d%2) + 12*r*(r+1) + 194*d + 288*s + 536
def anchorAt (s q d : ℕ) := (gross q d - cost s (remaining q d) d) / 24

structure Aligned (s q d z : ℕ) : Prop where
  large : 7 ≤ q
  lower : firstD q ≤ d
  upper : d ≤ lastD q
  round : Round z (remaining q d) (d-8)
  exact_time : 24*z + cost s (remaining q d) d = gross q d

variable {s q d z : ℕ}

theorem Aligned.location (h : Aligned s q d z) : anchorAt s q d = z := by
  rw [anchorAt,← h.exact_time,Nat.add_sub_cancel]
  omega

theorem initial_alignment : Aligned 0 7 9 69 :=
  ⟨by decide,by decide,by decide,first_round,by decide⟩

theorem extent_formula (hd : 8 ≤ d) :
    4*extent (d-8) + 52 + ((d+1)%2) = (d+1)^2 := by
  have h := extent_squares (d-8)
  rw [show d-8+9=d+1 by omega] at h
  have hmod : (d+1)^2 % 4 = (d+1)%2 := by
    let k := (d+1)/2
    rcases Nat.mod_two_eq_zero_or_one (d+1) with e|e
    · have w : d+1 = 2*k := by unfold k; omega
      rw [e,show (d+1)^2 = 4*k^2 by rw [w]; ring]
      omega
    · have w : d+1 = 2*k+1 := by unfold k; omega
      rw [e,show (d+1)^2 = 4*(k^2+k)+1 by rw [w]; ring]
      omega
  omega

theorem Aligned.successor (h : Aligned s q d z) (hd : d < lastD q) :
    Aligned s q (d+1) (nextZ z (remaining q d) (d-8)) := by
  have hlo := h.lower
  have h8 : 8 ≤ d := by unfold firstD at hlo; omega
  have hr : remaining q d = remaining q (d+1)+1 := by unfold remaining; omega
  have hn := h.round.next
  rw [show nextR (remaining q d) (d-8) = remaining q (d+1) by simp [hr,nextR],
      show nextJ (remaining q d) (d-8) = d+1-8 by simp [hr,nextJ]; omega] at hn
  refine ⟨h.large,by omega,by omega,hn,?_⟩
  have eq := h.exact_time
  rw [hr] at eq
  rw [hr,nextZ]
  unfold gross cost at eq ⊢
  have hp : d%2 + (d+1)%2 = 1 := by omega
  nlinarith only [eq,hp,extent_formula h8]

theorem Aligned.merger (h : Aligned s q (lastD q) z) :
    Aligned (s+1) (2*q) (firstD (2*q)) (nextZ z (remaining q (lastD q)) (lastD q-8)) := by
  have hl := h.large
  have f : firstD (2*q) = 2*q+1 := by unfold firstD; omega
  have r0 : remaining q (lastD q) = 0 := Nat.sub_self _
  have r1 : remaining (2*q) (firstD (2*q)) = 2*q+1 := by unfold remaining lastD; omega
  have hn := h.round.next
  rw [show nextR (remaining q (lastD q)) (lastD q-8) = remaining (2*q) (firstD (2*q)) by
        rw [r0,r1]; simp [nextR,lastD]; omega,
      show nextJ (remaining q (lastD q)) (lastD q-8) = firstD (2*q)-8 by
        rw [r0,f]; simp [nextJ,lastD]; omega] at hn
  refine ⟨by omega,le_rfl,by unfold lastD; omega,hn,?_⟩
  have eq := h.exact_time
  have he := extent_formula (show 8 ≤ lastD q by unfold lastD; omega)
  rw [r0] at eq
  rw [r0,r1,f,nextZ]
  unfold gross cost lastD at eq ⊢
  unfold lastD at he
  rw [show (2*q+2)%2=0 by omega] at eq
  rw [show (2*q+2+1)%2=1 by omega] at he
  rw [show (2*q+1)%2=1 by omega]
  nlinarith only [eq,he]

def Era (s q : ℕ) := Aligned s q (firstD q) (anchorAt s q (firstD q))

theorem first_era : Era 0 7 := by
  unfold Era
  rw [show firstD 7=9 by decide,initial_alignment.location]
  exact initial_alignment

theorem Era.inside (h : Era s q) (hl : firstD q ≤ d) (hr : d ≤ lastD q) :
    Aligned s q d (anchorAt s q d) := by
  induction d,hl using Nat.le_induction with
  | base => exact h
  | succ d _ ih =>
    have g := (ih (by omega)).successor (by omega)
    rw [g.location]
    exact g

theorem Era.final (h : Era s q) :
    Aligned s q (lastD q) (anchorAt s q (lastD q)) := by
  have hq := (show Aligned _ _ _ _ from h).large
  exact h.inside (by unfold firstD lastD; omega) le_rfl

theorem Era.next (h : Era s q) : Era (s+1) (2*q) := by
  unfold Era
  rw [h.final.merger.location]
  exact h.final.merger

theorem Era.lower_next (h : Era s q) :
    q ≤ anchorAt (s+1) (2*q) (firstD (2*q)) := by
  have hq := h.final.large
  rw [h.final.merger.location]
  unfold nextZ lastD
  obtain ⟨k,hk⟩ : ∃ k, 2*q+2-8=k+2 := ⟨2*q-8,by omega⟩
  rw [hk,extent]
  omega

end Hiccup
