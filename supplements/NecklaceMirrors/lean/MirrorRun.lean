import MirrorBridge
import RunWeighted

/-! # Axis imbalance for primitive run necklaces

All results below concern concrete cardinalities of rotation classes of positive
run-length pairs. There are no counting hypotheses. -/

namespace Mirror

noncomputable def runCounts : Counts := ⟨Run.M, Run.L, Run.bead, Run.gap⟩

theorem runLaws : Laws runCounts := by
  apply laws_of_weighted_roots runCounts rfl rfl
  intro x k _ _
  exact Run.weighted_roots x.a x.b x.r k x.coprime

end Mirror

namespace Run

variable {a b r : ℕ}

theorem halving (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (bead (2*a) (2*b) (2*r) : ℤ) - gap (2*a) (2*b) (2*r) =
      (r : ℤ) * M a b r + Mirror.epsilon a b r * L a b r :=
  Mirror.halving Mirror.runLaws hr ha hb

theorem total_zero_iff (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    M a b r = 0 ↔ a = r ∧ b = r ∧ 1 < r :=
  Mirror.total_zero_iff Mirror.runLaws hr ha hb

theorem lower_bound (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    (r - 1) * M a b r + gap (2*a) (2*b) (2*r) ≤ bead (2*a) (2*b) (2*r) :=
  Mirror.lower_bound Mirror.runLaws hr ha hb

theorem dominance (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    gap (2*a) (2*b) (2*r) ≤ bead (2*a) (2*b) (2*r) :=
  Mirror.dominance Mirror.runLaws hr ha hb

theorem tie_iff (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    bead (2*a) (2*b) (2*r) = gap (2*a) (2*b) (2*r) ↔
      (a = r ∧ b = r) ∨ (r = 1 ∧ a % 2 = 1 ∧ b % 2 = 1) :=
  Mirror.tie_iff Mirror.runLaws hr ha hb

end Run
