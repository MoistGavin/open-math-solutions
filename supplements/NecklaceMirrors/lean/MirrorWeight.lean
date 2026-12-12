import RunCore

namespace Mirror

def score (n : ℕ) : ℤ := if n % 2 = 1 then 1 else -1

variable {r a b : ℕ} [NeZero r]

/-- A run contributes precisely when the reflection fixes it. Its midpoint is
a bead for odd length and a gap for even length. -/
def rowWeight (x : Run.Row (ZMod r) a) (s : ZMod r) : ℤ :=
  ∑ i : ZMod r, if s = i + i then score (x.len i) else 0

/-- On a marked word the two run midpoints give +2, -2, or zero. -/
def weight (p : Run.Runs r a b) (s : ZMod r) : ℤ :=
  rowWeight p.1 s + rowWeight p.2 (s-1)

end Mirror
