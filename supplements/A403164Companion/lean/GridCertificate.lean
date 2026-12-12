import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Basic

/-!
Grid calculations for A403164. The prescribed cycle labels have odd ranks,
the gaps even ranks. Strict comparisons of ranks force strict comparisons of
coordinates. The finite certificates use ordinary kernel reduction.
-/
namespace IncCycles.Grid
abbrev Cell := ℕ × ℕ
abbrev lt (a b : Cell) := a.1 < b.1 ∧ a.2 < b.2
abbrev le (a b : Cell) := a.1 ≤ b.1 ∧ a.2 ≤ b.2
abbrev gap (x y : ℕ) : Cell := (2*x,2*y)

def one : List Cell := [(1,3),(3,5),(5,1)]
def two : List Cell := [(1,7),(3,5),(5,11),(7,9),(9,1),(11,3)]
def extraOne : List Cell :=
  [(0,4),(0,6),(2,2),(2,6),(4,0),(4,4),(6,0),(6,2)]
def extraTwo : List Cell :=
  [(0,10),(0,12),(2,6),(2,12),(4,4),(6,2),(6,10),(8,8),(10,0),(10,6),(12,0),(12,2)]

abbrev safe (s : List Cell) (c : Cell) :=
  ∀ a ∈ s, ∀ b ∈ s,
    ¬ (lt a b ∧ lt b c) ∧ ¬ (lt a c ∧ lt c b) ∧ ¬ (lt c a ∧ lt a b)

abbrev witnessed (s : List Cell) (c : Cell) :=
  ∃ a ∈ s, lt a c ∨ lt c a

abbrev decreasing (l : List Cell) := ∀ a ∈ l, ∀ b ∈ l, le a b → a = b

abbrev separated (s : List Cell) (z : Cell) (corner : List Cell) :=
  ∀ a ∈ s, (le a z ∨ le z a) → a ∈ corner

def blockOne : List Cell := [(0,4),(2,6),(0,6)]
def blockTwo : List Cell := [(0,10),(2,12),(0,12)]

def lowOne : List Cell := [(0,4),(1,3),(2,2),(4,0)]
def highOne : List Cell := [(2,6),(3,5),(4,4),(6,2)]
def lowTwo : List Cell := [(0,10),(1,7),(2,6),(3,5),(4,4),(6,2),(9,1),(10,0)]
def highTwo : List Cell := [(2,12),(5,11),(6,10),(7,9),(8,8),(10,6),(11,3),(12,2)]

set_option maxHeartbeats 1500000 in
theorem one_table : ∀ x y : Fin 4, safe one (gap x y) ∧ safe one (gap y x) ↔
    gap x y ∈ extraOne := by decide

set_option maxHeartbeats 3000000 in
theorem two_table : ∀ x y : Fin 7, safe two (gap x y) ∧ safe two (gap y x) ↔
    gap x y ∈ extraTwo := by decide

/-- Grid checks independent of the lengths of the gaps. -/
abbrev cert (s extras lo hi corner : List Cell) (z : Cell) :=
  (∀ c ∈ extras, c = z ∨ c = z.swap ∨ witnessed s c) ∧
  separated (s ++ extras) z corner ∧
  separated (s ++ extras) z.swap (corner.map Prod.swap) ∧
  decreasing lo ∧ decreasing hi

theorem verify_one : cert one extraOne lowOne highOne blockOne (0,6) := by decide
theorem verify_two : cert two extraTwo lowTwo highTwo blockTwo (0,12) := by decide

abbrev covers (s lo hi : List Cell) (z : Cell) :=
  ∀ a ∈ s, a = z ∨ a = z.swap ∨ a ∈ lo ∨ a ∈ hi

theorem cover_two : covers (two ++ extraTwo) lowTwo highTwo (0,12) := by decide

def lowNoX : List Cell := [(1,3),(2,2),(5,1)]
def highNoY : List Cell := [(3,5),(4,4),(5,1)]

theorem cover_no_x : decreasing lowNoX ∧
    ∀ c ∈ one ++ extraOne, c ≠ (0,4) → c ≠ (4,0) →
      c = (0,6) ∨ c = (6,0) ∨ c ∈ lowNoX ∨ c ∈ highOne := by decide
theorem cover_no_y : decreasing highNoY ∧
    ∀ c ∈ one ++ extraOne, c ≠ (2,6) → c ≠ (6,2) →
      c = (0,6) ∨ c = (6,0) ∨ c ∈ lowOne ∨ c ∈ highNoY := by decide

end IncCycles.Grid
