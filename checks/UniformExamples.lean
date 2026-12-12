import OracleTest

open LatticeTransitivity LatticeTransitivity.Oracle

/- These are executable smoke tests of the language algorithm.
The verification of the algorithm itself is the theorem accepts_iff. -/

-- A singleton is realized for the all-true spectrum.
#eval accepts (d := 1) (fun _ => true) ∅ {0}        -- true
#eval accepts (d := 1) (fun _ => true) {0} ∅        -- false

-- Contradictory and consistent one-cell requirements.
#eval accepts (d := 1) (fun _ => false) {0} {0}     -- false
#eval accepts (d := 1) (fun _ => false) {0} {1}     -- true

-- Two occurrences of one line marker.
def linePair : Finset (Lattice 0) :=
  let a : Lattice 0 := step (.inl 0)
  {0, a, a + a, a + a + a}

#eval accepts (d := 0) (fun _ => false) linePair ∅              -- false
#eval accepts (d := 0) (fun v => decide (v ≠ 0)) linePair ∅     -- true

-- The active mod-2 marker for the odd spectrum in rank one.
def triplePair (b : ℤ) : Finset (Lattice 0) :=
  let gap : Lattice 0 := step (.inr (code 2 3 3))
  let a : Lattice 0 := fun _ => b
  {0, a, gap, gap + a, gap + gap, gap + gap + a}

#eval accepts (d := 0) (fun v => decide (v 0 % 2 = 1)) (triplePair 2) ∅  -- true
#eval accepts (d := 0) (fun v => decide (v 0 % 2 = 1)) (triplePair 3) ∅  -- false
#eval accepts (d := 0) (fun v => decide (v ≠ 0)) (triplePair 3) ∅        -- true
