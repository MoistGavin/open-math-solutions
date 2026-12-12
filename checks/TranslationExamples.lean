import RankCompletion
import Mathlib.Data.Fin.VecNotation

open LatticeTransitivity

def vec (x y : ℤ) : Lattice 1 := ![x,y]
def axes : Finset (Lattice 1) := {vec 1 0,vec 0 1}
def triple := insert (vec 1 1) axes

-- The two axes can both be transitive while the double is not.
#guard compatible axes {vec 2 0}

-- Adding the diagonal forces every power of two on those three lines.
#guard !compatible triple {vec 2 0}
#guard implies triple (vec 0 4)
#guard implies triple (vec (-8) (-8))

-- Reduction modulo three still gives a separating character.
#guard compatible triple {vec 3 0, vec 0 6, vec 3 3}
#guard !implies triple (vec 1 (-1))

-- Cover all four directions modulo three as well.
def four := insert (vec 1 (-1)) triple
#guard implies four (vec 6 0)
#guard !implies four (vec 5 0)

-- Zero can only be transitive on a singleton.
#guard !compatible {vec 0 0} {vec 4 3}
#guard compatible ∅ {vec 0 0, vec 4 3}

-- The same procedure accepts finite data in higher dimensions.
def req3 : Finset (Lattice 2) := {![1,0,0], ![0,1,0], ![1,1,0]}
#guard implies req3 ![2,0,0]
#guard !implies req3 ![0,0,1]
