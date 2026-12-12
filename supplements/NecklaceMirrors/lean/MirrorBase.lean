import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic inputs to the necklace halving theorem

All triples are (number of ones, number of zeros, half the number of color changes).
A ray starts at a feasible triple with no common factor. The positive multiples
of that triple are precisely the family in which repeating a block is possible.
-/

namespace Mirror

/-- A normalized triple. A necklace at scale k has k times each parameter. -/
structure Ray where
  a : ℕ
  b : ℕ
  r : ℕ
  pos : 0 < r
  le_a : r ≤ a
  le_b : r ≤ b
  coprime : Nat.gcd a (Nat.gcd b r) = 1

abbrev Triple (α : Type) := ℕ → ℕ → ℕ → α

abbrev Ray.eval {α : Type} (x : Ray) (f : Triple α) (k : ℕ) :=
  f (k * x.a) (k * x.b) (k * x.r)

/-- Number of positive compositions of n into r parts, used only for n,r positive. -/
def comp (n r : ℕ) : ℕ := Nat.choose (n - 1) (r - 1)

def tuples (a b r : ℕ) : ℕ := comp a r * comp b r

/-- Fixed words at one axis through two gaps for a doubled triple. -/
def foldedGap (a b r : ℕ) : ℕ :=
  comp a (r+1) * comp b r + comp a r * comp b (r+1)

/-- Fixed words at one axis through two beads for a doubled triple. -/
def foldedBead (a b r : ℕ) : ℕ :=
  comp (a+1) (r+1) * comp b r + comp a r * comp (b+1) (r+1)

/-- At odd scale and even length on a normalized ray there is at most one
axis type. The number below is the average over all reflection parameters. -/
def foldedOdd (a b r : ℕ) : ℕ :=
  if r % 2 = 1 then tuples ((a+1)/2) ((b+1)/2) ((r+1)/2) else 0

/-- The four counts are taken up to rotations, and only for primitive words.
M counts all classes, L counts reflective ones. The last two count even-length
classes with a mirror through two beads or two gaps. -/
structure Counts where
  M : Triple ℕ
  L : Triple ℕ
  bead : Triple ℕ
  gap : Triple ℕ

def Counts.rooted (c : Counts) (a b r : ℕ) : ℕ := r * c.M a b r

/-- At odd length the two-axis difference is zero by convention. -/
def Counts.delta (c : Counts) (a b r : ℕ) : ℤ :=
  if a % 2 = b % 2 then (c.bead a b r : ℤ) - c.gap a b r else 0

def epsilon (a b r : ℕ) : ℤ :=
  if r % 2 = 1 then 1 - (↑(a % 2) : ℤ) - ↑(b % 2) else 0

/-- Each field is an explicit combinatorial hypothesis, prior to inversion.
The root count comes from recording a first one-run. The two folding laws are
about unrestricted labeled words, allowing all possible repetitions. -/
structure Laws (c : Counts) : Prop where
  subset : ∀ a b r, 0 < r → r ≤ a → r ≤ b → c.L a b r ≤ c.M a b r
  root : ∀ (x : Ray) k, 0 < k →
    ∑ d ∈ k.divisors, x.eval c.rooted d = x.eval tuples k
  doubleFold : ∀ (x : Ray) k, 0 < k →
    2 * (∑ d ∈ (2*k).divisors, x.eval c.delta d) =
      Int.ofNat (x.eval foldedBead k) - Int.ofNat (x.eval foldedGap k)
  oddFold : ∀ (x : Ray) k, k % 2 = 1 → x.a % 2 = x.b % 2 →
    (∑ d ∈ k.divisors, x.eval c.L d) = x.eval foldedOdd k ∧
    (∑ d ∈ k.divisors, x.eval c.delta d) =
      (if x.a % 2 = 1 then 1 else -1) * Int.ofNat (x.eval foldedOdd k)

theorem normalize {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    ∃ (x : Ray) (k : ℕ), 0 < k ∧ k * x.a = a ∧ k * x.b = b ∧ k * x.r = r := by
  let g := Nat.gcd a (Nat.gcd b r)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (hr.trans_le ha)
  have ga : g ∣ a := Nat.gcd_dvd_left _ _
  have gb' : g ∣ Nat.gcd b r := Nat.gcd_dvd_right _ _
  have gb : g ∣ b := gb'.trans (Nat.gcd_dvd_left _ _)
  have gr : g ∣ r := gb'.trans (Nat.gcd_dvd_right _ _)
  have cop : Nat.gcd (a / g) (Nat.gcd (b / g) (r / g)) = 1 := by
    rw [Nat.gcd_div gb gr, Nat.gcd_div ga gb']
    exact Nat.div_self hg
  refine ⟨⟨a/g, b/g, r/g, Nat.div_pos (Nat.le_of_dvd hr gr) hg,
    Nat.div_le_div_right ha, Nat.div_le_div_right hb, cop⟩, g, hg, ?_, ?_, ?_⟩
  · exact Nat.mul_div_cancel' ga
  · exact Nat.mul_div_cancel' gb
  · exact Nat.mul_div_cancel' gr

theorem comp_pascal {a r : ℕ} (ha : 0 < a) (hr : 0 < r) :
    comp (a+1) (r+1) = comp a r + comp a (r+1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp [comp, Nat.choose_succ_succ]

theorem folded_difference {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (foldedBead a b r : ℤ) - foldedGap a b r = 2 * (tuples a b r : ℤ) := by
  unfold foldedBead foldedGap tuples
  rw [comp_pascal (hr.trans_le ha) hr, comp_pascal (hr.trans_le hb) hr]
  push_cast
  ring

end Mirror
