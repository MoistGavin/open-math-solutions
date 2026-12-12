/-
Plane sections of the tetrahedral stacking graph.
Coordinates are the integer coordinates of the programs in OEIS
A403005, A403066 and A403291. No periodicity is assumed here.
-/
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false
namespace DiamondNet

abbrev Point := ℤ × ℤ
abbrev Budget := ℕ × ℕ

/-- The three shortest displacement vectors, with either sign. -/
def Shift (s : Bool) (u v : Point) : Prop :=
  if s then
     (v.1 = u.1 + 1 ∧ v.2 = u.2 + 1)
   ∨ (v.1 = u.1 - 2 ∧ v.2 = u.2 + 1)
   ∨ (v.1 = u.1 + 1 ∧ v.2 = u.2 - 2)
  else
     (v.1 = u.1 - 1 ∧ v.2 = u.2 - 1)
   ∨ (v.1 = u.1 + 2 ∧ v.2 = u.2 - 1)
   ∨ (v.1 = u.1 - 1 ∧ v.2 = u.2 + 2)

theorem shift_reverse (s : Bool) (u v : Point) :
    Shift s u v ↔ Shift (!s) v u := by
  cases s <;> simp [Shift] <;> omega

def grow (s : Bool) (b : Budget) : Budget :=
  if s then (b.1+1,b.2) else (b.1,b.2+1)

def pad (b : Budget) (m : ℕ) : Budget := (b.1+m,b.2+m)

theorem grow_pad (s : Bool) (b : Budget) (m : ℕ) :
    grow s (pad b m) = pad (grow s b) m := by
  cases s <;> simp [grow,pad] <;> omega

theorem grow_both (s : Bool) (b : Budget) (m : ℕ) :
    grow (!s) (pad (grow s b) m) = pad b (m+1) := by
  cases s <;> simp [grow,pad] <;> omega

/-- A triangle with its three corners cut, described by three pairs of bounds. -/
def InHex (b : Budget) (i j : ℤ) : Prop :=
  - (b.2 : ℤ) ≤ i ∧ i ≤ b.1 ∧
  - (b.2 : ℤ) ≤ j ∧ j ≤ b.1 ∧
  - (b.2 : ℤ) ≤ i+j ∧ i+j ≤ b.1

def place (o : Point) (b : Budget) (z : Point) : Point :=
  (o.1 + (b.1 : ℤ) - (b.2 : ℤ) - 3*z.1,
   o.2 + (b.1 : ℤ) - (b.2 : ℤ) - 3*z.2)

def Disk (o : Point) (b : Budget) (v : Point) : Prop :=
  ∃ i j, InHex b i j ∧ place o b (i,j) = v

theorem disk_start (o v : Point) : Disk o (0,0) v ↔ o = v := by
  constructor
  · rintro ⟨i,j,h,rfl⟩
    simp [InHex] at h
    apply Prod.ext <;> simp [place] <;> omega
  · rintro rfl
    exact ⟨0,0,by simp [InHex],by simp [place]⟩

theorem disk_nested (o : Point) (b : Budget) (m : ℕ) (v : Point)
    (h : Disk o (pad b m) v) : Disk o (pad b (m+1)) v := by
  obtain ⟨i,j,hi,rfl⟩ := h
  refine ⟨i,j,?_,?_⟩
  · simp [InHex,pad] at *
    omega
  · simp [place,pad]
    omega

/-- Exact effect of one interlayer edge on all the positions in a slice. -/
theorem disk_step (o : Point) (s : Bool) (b : Budget) (v : Point) :
    (∃ u, Disk o b u ∧ Shift s u v) ↔ Disk o (grow s b) v := by
  constructor
  · rintro ⟨_,⟨i,j,h,rfl⟩,e⟩
    unfold InHex at h
    cases s
    · simp [grow,Shift,place] at e ⊢
      rcases e with e|e|e
      · exact ⟨i,j,by simp [InHex,place,Prod.ext_iff]; omega⟩
      · exact ⟨i-1,j,by simp [InHex,place,Prod.ext_iff]; omega⟩
      · exact ⟨i,j-1,by simp [InHex,place,Prod.ext_iff]; omega⟩
    · simp [grow,Shift,place] at e ⊢
      rcases e with e|e|e
      · exact ⟨i,j,by simp [InHex,place,Prod.ext_iff]; omega⟩
      · exact ⟨i+1,j,by simp [InHex,place,Prod.ext_iff]; omega⟩
      · exact ⟨i,j+1,by simp [InHex,place,Prod.ext_iff]; omega⟩
  · rintro ⟨i,j,h,rfl⟩
    cases s
    · have alternatives : InHex b i j ∨ InHex b (i+1) j ∨ InHex b i (j+1) := by
        simp [InHex,grow] at h ⊢
        omega
      rcases alternatives with e|e|e
      · exact ⟨_,⟨i,j,e,rfl⟩,by simp [Shift,place,grow]; omega⟩
      · exact ⟨_,⟨i+1,j,e,rfl⟩,by simp [Shift,place,grow]; omega⟩
      · exact ⟨_,⟨i,j+1,e,rfl⟩,by simp [Shift,place,grow]; omega⟩
    · have alternatives : InHex b i j ∨ InHex b (i-1) j ∨ InHex b i (j-1) := by
        simp [InHex,grow] at h ⊢
        omega
      rcases alternatives with e|e|e
      · exact ⟨_,⟨i,j,e,rfl⟩,by simp [Shift,place,grow]; omega⟩
      · exact ⟨_,⟨i-1,j,e,rfl⟩,by simp [Shift,place,grow]; omega⟩
      · exact ⟨_,⟨i,j-1,e,rfl⟩,by simp [Shift,place,grow]; omega⟩

def span (s : ℕ → Bool) : ℕ → Budget
  | 0 => (0,0)
  | d+1 => grow (s d) (span s d)

theorem span_sum (s : ℕ → Bool) (d : ℕ) :
    (span s d).1 + (span s d).2 = d := by
  induction d with
  | zero => rfl
  | succ d ih => cases e : s d <;> simp [span,grow,e] <;> omega

def Band (o : Point) (s : ℕ → Bool) (m d : ℕ) (v : Point) :=
  d ≤ m ∧ Disk o (pad (span s d) (m-d)) v

theorem band_nested {o : Point} {s : ℕ → Bool} {m d : ℕ} {v : Point}
    (h : Band o s m d v) : Band o s (m+1) d v := by
  exact ⟨by have := h.1; omega, by
    rw [show m+1-d=m-d+1 by have := h.1; omega]
    exact disk_nested _ _ _ _ h.2⟩

theorem advance (o v : Point) (s : ℕ → Bool) (m d : ℕ) :
    (∃ u, Band o s m d u ∧ Shift (s d) u v) ↔ Band o s (m+1) (d+1) v := by
  simp only [Band,span,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub, and_assoc,
    exists_and_left,disk_step,grow_pad]

theorem recede (o v : Point) (s : ℕ → Bool) (m d : ℕ) :
    (∃ u, Band o s m (d+1) u ∧ Shift (!(s d)) u v) ↔ d+1 ≤ m ∧ Band o s m d v := by
  simp only [Band,span,and_assoc,exists_and_left,disk_step,grow_both]
  by_cases h : d+1 ≤ m
  · simp [h,show d ≤ m by omega,show m-(d+1)+1=m-d by omega]
  · simp [h]

end DiamondNet
