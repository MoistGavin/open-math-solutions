import Frames
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi

/-!
Each position receives one role. L and Y together are the domain of the
corner. T and R are its target. T stands for the transpose of X. PT and
QT stand for the transposes of the two optional middle cells. The letters
A through F indicate the individual prescribed cycle labels.

The Boolean d is true for two triangles and false for one.
-/
namespace IncCycles.Placement
open Grid

inductive Role
  | L | Y | T | R | H | K | P | PT | Q | QT | A | B | C | D | E | F
  deriving DecidableEq

instance : Fintype Role := Fintype.ofList
  [.L,.Y,.T,.R,.H,.K,.P,.PT,.Q,.QT,.A,.B,.C,.D,.E,.F] (by intro x; cases x <;> decide)

inductive Band
  | W | V | H | K | P | PT | Q | QT | A | B | C | D | E | F
  deriving DecidableEq

instance : Fintype Band := Fintype.ofList
  [.W,.V,.H,.K,.P,.PT,.Q,.QT,.A,.B,.C,.D,.E,.F] (by intro x; cases x <;> decide)

def band : Role → Band
  | .L | .Y => .W
  | .T | .R => .V
  | .H => .H
  | .K => .K
  | .P => .P
  | .PT => .PT
  | .Q => .Q
  | .QT => .QT
  | .A => .A
  | .B => .B
  | .C => .C
  | .D => .D
  | .E => .E
  | .F => .F

def mate : Band → Band
  | .W => .V
  | .V => .W
  | .P => .PT
  | .PT => .P
  | .Q => .QT
  | .QT => .Q
  | .A => .B
  | .B => .C
  | .C => .A
  | .D => .E
  | .E => .F
  | .F => .D
  | b => b

theorem mate_inj : Function.Injective mate := by
  have h : ∀ a b, mate a = mate b → a = b := by decide
  exact fun _ _ => h _ _

def tri : Band → Bool
  | .A | .B | .C | .D | .E | .F => true
  | _ => false

def spin : Role → Role
  | .A => .B
  | .B => .C
  | .C => .A
  | .D => .E
  | .E => .F
  | .F => .D
  | r => r

def live (d : Bool) : Role → Bool
  | .D | .E | .F | .P | .PT | .Q | .QT => d
  | _ => true

/-- Slots on the grid. Inactive slots in the one-triangle case have
distinct dummy ranks so that the two-slot encoding is always injective. -/
def row (d : Bool) : Role → Fin 13
  | .L => 0
  | .A => 1
  | .Y => 2
  | .P => if d then 2 else 7
  | .D => if d then 3 else 11
  | .H => if d then 4 else 2
  | .E => if d then 5 else 12
  | .PT => if d then 6 else 8
  | .Q => if d then 6 else 9
  | .B => if d then 7 else 3
  | .K => if d then 8 else 4
  | .C => if d then 9 else 5
  | .T => if d then 10 else 4
  | .QT => 10
  | .F => if d then 11 else 12
  | .R => if d then 12 else 6

def lane : Role → Bool
  | .Y | .T | .PT | .F => true
  | _ => false

theorem code_inj : ∀ d a b, row d a = row d b → lane a = lane b → a = b := by decide

abbrev edge (a b : Role) :=
  band b = mate (band a) ∧ ¬(a = .Y ∧ b = .T) ∧ ¬(a = .T ∧ b = .Y)

theorem spin_edge : ∀ u v, tri (band u) → edge u v → v = spin u := by decide

def rc (d : Bool) (u v : Role) : Cell := ((row d u).val,(row d v).val)

def base (d : Bool) := if d then two else one
def more (d : Bool) := if d then extraTwo else extraOne
def corner (d : Bool) := if d then blockTwo else blockOne
def peak (d : Bool) : Cell := (0,if d then 12 else 6)
def size (d : Bool) : ℕ := if d then 6 else 3

/-- Read a role from the cell of the permutation entry. -/
def read (d : Bool) (v : Cell) : Role :=
  match v.1 with
  | 0 => .L
  | 1 => .A
  | 2 => if v.2 = (peak d).2 then .Y else if d then .P else .H
  | 3 => if d then .D else .B
  | 4 => if d then .H else if v.2 = 0 then .T else .K
  | 5 => if d then .E else .C
  | 6 => if d then (if v.2 = 2 then .PT else .Q) else .R
  | 7 => .B
  | 8 => .K
  | 9 => .C
  | 10 => if v.2 = 0 then .T else .QT
  | 11 => .F
  | _ => .R

set_option maxHeartbeats 1500000 in
theorem edge_table : ∀ d u v, live d u → live d v → edge u v →
    read d (rc d u v) = u ∧
    rc d u v ∈ base d ++ more d ∧
    (rc d u v ∈ base d ↔ tri (band u)) ∧
    (rc d u v ∈ corner d ↔ band u = .W) ∧
    (rc d u v ∈ (corner d).map Prod.swap ↔ band u = .V) ∧
    (rc d u v = peak d ↔ u = .L ∧ v = .R) ∧
    (rc d u v = (peak d).swap ↔ u = .R ∧ v = .L) := by decide

theorem role_table : ∀ d u, live d u →
    ((row d u).val % 2 = 1 ↔ tri (band u)) ∧
    (row d u).val ≤ 2*size d ∧
    (tri (band u) → rc d u (spin u) ∈ base d) ∧
    (∀ v, live d v → row d u = row d v → tri (band u) → u = v) := by decide

theorem read_table : ∀ d, ∀ c ∈ base d ++ more d,
    live d (read d c) ∧ (row d (read d c)).val = c.1 ∧
    (c ∈ base d ↔ tri (band (read d c))) ∧
    (c ∈ base d → rc d (read d c) (spin (read d c)) = c) ∧
    (c ∉ base d → edge (read d c) (read d c.swap)) := by decide

theorem prescribed_table : ∀ d, ∀ u, live d u → tri (band u) →
    read d (rc d u (spin u)) = u ∧ live d (spin u) ∧ edge u (spin u) := by decide

theorem base_unique : ∀ d, ∀ a ∈ base d, ∀ b ∈ base d,
    a.1 = b.1 → a = b := by decide

end IncCycles.Placement
