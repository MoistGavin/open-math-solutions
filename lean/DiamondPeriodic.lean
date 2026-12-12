/-
Periodic stacks with balanced signs. The full coordination sequence
has a linear increment over two stacking periods from distance one.
-/
import DiamondCoordination

set_option autoImplicit false
namespace DiamondNet

def Balanced (s : ℕ → Bool) (b : ℕ) : Prop :=
  (∀ i, s (i + 2*b) = s i) ∧ span s (2*b) = (b,b)

theorem Balanced.shift {s : ℕ → Bool} {b : ℕ} (h : Balanced s b) (m : ℕ) :
    span s (m+2*b) = pad (span s m) b := by
  induction m with
  | zero => simpa [span,pad] using h.2
  | succ m ih =>
    rw [show m+1+2*b=m+2*b+1 by omega,span,h.1,ih,span,grow_pad]

theorem Balanced.increment {s : ℕ → Bool} {b : ℕ} (h : Balanced s b) (m : ℕ) :
    cross s (m+2*b) = cross s m + b*m + b^2 := by
  unfold cross
  rw [h.shift]
  simp only [pad]
  calc
    _ = (span s m).1*(span s m).2 + b*((span s m).1+(span s m).2) + b^2 := by ring
    _ = _ := by rw [span_sum]

structure Repeat (g : Stack) (b : ℕ) : Prop where
  up : Balanced g.up b
  dn : Balanced g.dn b

theorem Repeat.increment {g : Stack} {b : ℕ} (h : Repeat g b) {n : ℕ} (hn : 0 < n) :
    coord g (n+4*b) = coord g n + 21*b*(n+2*b) := by
  rcases show (∃ m, n = 2*m) ∨ (∃ m, n = 2*m+1) by
    by_cases e : n%2 = 0
    · exact Or.inl ⟨n/2,by omega⟩
    · exact Or.inr ⟨n/2,by omega⟩ with ⟨m,rfl⟩|⟨m,rfl⟩
  · rw [show 2*m+4*b = 2*(m+2*b) by ring,coord_even g (by omega),
      coord_even g (by omega),h.up.increment,h.dn.increment]
    ring
  · rw [show 2*m+1+4*b=2*(m+2*b)+1 by ring,coord_odd,coord_odd,
      show m+2*b+1=m+1+2*b by ring,h.up.increment,h.dn.increment]
    ring

theorem Repeat.recurrence {g : Stack} {b : ℕ} (h : Repeat g b) {m : ℕ} (hm : 0 < m) :
    coord g (m+2+4*b) + coord g (m+4*b) + 2*coord g (m+1) =
    2*coord g (m+1+4*b) + coord g (m+2) + coord g m := by
  rw [h.increment (n:=m+2) (by omega),h.increment hm,h.increment (n:=m+1) (by omega)]
  ring

/-- The layer names A,B,C have integer labels 0,1,2. -/
def stacking (L : ℤ → ℤ) (k₀ : ℤ) : Stack :=
  ⟨fun k => decide ((L (k+1) - L k) % 3 = 1), k₀, (L k₀,L k₀)⟩

def abac (k : ℤ) : ℤ :=
  if k % 4 = 1 then 1 else if k % 4 = 3 then 2 else 0

def abcacb (k : ℤ) : ℤ :=
  if k % 6 = 1 ∨ k % 6 = 5 then 1 else if k % 6 = 2 ∨ k % 6 = 4 then 2 else 0

def net4 := stacking abac 1
def net6h := stacking abcacb 0
def net6c := stacking abcacb 1

theorem periodic_stack (L : ℤ → ℤ) (k₀ : ℤ) (b : ℕ)
    (h : ∀ k : ℤ, L (k + ↑(2*b)) = L k)
    (hu : span (stacking L k₀).up (2*b) = (b,b))
    (hd : span (stacking L k₀).dn (2*b) = (b,b)) :
    Repeat (stacking L k₀) b := by
  have hs (k : ℤ) : (stacking L k₀).sign (k + ↑(2*b)) = (stacking L k₀).sign k := by
    simp only [stacking,show k + ↑(2*b) + 1 = k + 1 + ↑(2*b) by omega,h]
  refine ⟨⟨?_,hu⟩,⟨?_,hd⟩⟩
  · intro i
    unfold Stack.up
    rw [Nat.cast_add,← add_assoc,hs]
  · intro i
    unfold Stack.dn
    rw [← hs ((stacking L k₀).base + (-((↑(i+2*b):ℤ)+1)))]
    congr 2
    omega

theorem rep4 : Repeat net4 2 :=
  periodic_stack abac 1 2 (by
    intro k
    unfold abac
    rw [show (k+↑(2*2:ℕ))%4=k%4 by omega]) (by decide) (by decide)

theorem rep6h : Repeat net6h 3 :=
  periodic_stack abcacb 0 3 (by
    intro k
    unfold abcacb
    rw [show (k+↑(2*3:ℕ))%6=k%6 by omega]) (by decide) (by decide)

theorem rep6c : Repeat net6c 3 :=
  periodic_stack abcacb 1 3 (by
    intro k
    unfold abcacb
    rw [show (k+↑(2*3:ℕ))%6=k%6 by omega]) (by decide) (by decide)

theorem a403005_shift (n : ℕ) (hn : 0 < n) :
    coord net4 (n+8) = coord net4 n + 42*(n+4) := rep4.increment hn

theorem a403066_shift (n : ℕ) (hn : 0 < n) :
    coord net6h (n+12) = coord net6h n + 63*(n+6) := rep6h.increment hn

theorem a403291_shift (n : ℕ) (hn : 0 < n) :
    coord net6c (n+12) = coord net6c n + 63*(n+6) := rep6c.increment hn

/-- Baker's empirical recurrence on the 4H hexagonal site. -/
theorem a403005 (n : ℕ) (hn : 11 ≤ n) :
    (coord net4 n : ℤ) = 2*coord net4 (n-1) - coord net4 (n-2) +
      coord net4 (n-8) - 2*coord net4 (n-9) + coord net4 (n-10) := by
  have h := rep4.recurrence (m:=n-10) (by omega)
  rw [show n-10+2+4*2=n by omega,show n-10+4*2=n-2 by omega,
    show n-10+1+4*2=n-1 by omega,show n-10+2=n-8 by omega,show n-10+1=n-9 by omega] at h
  omega

/-- Baker's empirical recurrence on the 6H hexagonal site. -/
theorem a403066 (n : ℕ) (hn : 15 ≤ n) :
    (coord net6h n : ℤ) = 2*coord net6h (n-1) - coord net6h (n-2) +
      coord net6h (n-12) - 2*coord net6h (n-13) + coord net6h (n-14) := by
  have h := rep6h.recurrence (m:=n-14) (by omega)
  rw [show n-14+2+4*3=n by omega,show n-14+4*3=n-2 by omega,
    show n-14+1+4*3=n-1 by omega,show n-14+2=n-12 by omega,show n-14+1=n-13 by omega] at h
  omega

theorem recurrence6c (n : ℕ) (hn : 15 ≤ n) :
    (coord net6c n : ℤ) = 2*coord net6c (n-1) - coord net6c (n-2) +
      coord net6c (n-12) - 2*coord net6c (n-13) + coord net6c (n-14) := by
  have h := rep6c.recurrence (m:=n-14) (by omega)
  rw [show n-14+2+4*3=n by omega,show n-14+4*3=n-2 by omega,
    show n-14+1+4*3=n-1 by omega,show n-14+2=n-12 by omega,show n-14+1=n-13 by omega] at h
  omega

end DiamondNet
