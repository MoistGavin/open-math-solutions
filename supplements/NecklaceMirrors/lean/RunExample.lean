import RunMoebius
import MirrorRun

/-! Numeric example with eight ones, eight zeros and four runs of each color.
All closed numerical terms are reduced by Lean's kernel. -/

namespace Run

theorem example_sums :
    T 8 8 4 = 1225 ∧ S 8 8 4 = 108 ∧ T 4 4 2 = 9 ∧ S 4 4 2 = 6 ∧
    P 8 8 4 = 1216 ∧ H 8 8 4 = 96 := by
  decide +kernel

/-- At (8,8,4) there are 304 primitive classes, including 24 self-mirror
classes. They split into 16 bead axes and 8 gap axes. The remainder form
140 unordered mirror pairs. -/
theorem example_counts :
    M 8 8 4 = 304 ∧ L 8 8 4 = 24 ∧ pairs 8 8 4 = 140 ∧
    bead 8 8 4 = 16 ∧ gap 8 8 4 = 8 := by
  obtain ⟨_,_,_,_,hp,hh⟩ := example_sums
  rw [P_eq (by decide) (by decide) (by decide)] at hp
  rw [H_eq (by decide) (by decide) (by decide)] at hh
  have hpair := mirror_partition 8 8 4
  have hsum := bead_add_gap 8 8 4 (by decide)
  have hsmall : P 4 4 2 = 8 := by decide +kernel
  rw [P_eq (by decide) (by decide) (by decide)] at hsmall
  have hdiff := halving (r := 2) (a := 4) (b := 4) (by decide) (by decide) (by decide)
  rw [show Mirror.epsilon 4 4 2 = 0 by decide, zero_mul, add_zero] at hdiff
  change (bead 8 8 4 : ℤ) - gap 8 8 4 = (2 : ℤ) * M 4 4 2 at hdiff
  omega

end Run
