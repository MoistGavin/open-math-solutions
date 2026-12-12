import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Aligning two rolling dice on the infinite square grid

Math Stack Exchange question 5158194. The model records the displacement from
the first die to the second, and the six distinct labels of each die indexed
by world direction. Rolls are quarter turns and never occupy the other cell.
All tables below are verified by the kernel in the subsequent lemmas.
-/

namespace Dice

/-- Directions are east, west, north, south, up, down in this order. -/
abbrev Face := Fin 6
abbrev Labels := Equiv.Perm Face
abbrev Spin := Fin 24

/-- The first four turns roll die 1 east, west, north, or south respectively.
The other four roll die 2 west, east, south, or north respectively.
Thus the displacement changes by the same amount in the two groups. -/
abbrev Turn := Fin 8

def dx (m : Turn) : ℤ := if m.val % 4 = 0 then 1 else if m.val % 4 = 1 then -1 else 0
def dy (m : Turn) : ℤ := if m.val % 4 = 2 then 1 else if m.val % 4 = 3 then -1 else 0

def reverseTurn (m : Turn) : Turn := ⟨m.val ^^^ 1, by
  fin_cases m <;> decide⟩

def faces (e w n s u d : Face) (a : Face) : Face :=
  match a.val with
  | 0 => e
  | 1 => w
  | 2 => n
  | 3 => s
  | 4 => u
  | _ => d

/-- The previous direction of a face now pointing in direction a. -/
def firstBack (m : Turn) : Face → Face :=
  match m.val with
  | 0 => faces 4 5 2 3 1 0
  | 1 => faces 5 4 2 3 0 1
  | 2 => faces 0 1 4 5 3 2
  | 3 => faces 0 1 5 4 2 3
  | 4 => faces 0 1 2 3 4 5
  | 5 => faces 0 1 2 3 4 5
  | 6 => faces 0 1 2 3 4 5
  | _ => faces 0 1 2 3 4 5

def secondBack (m : Turn) : Face → Face :=
  match m.val with
  | 0 => faces 0 1 2 3 4 5
  | 1 => faces 0 1 2 3 4 5
  | 2 => faces 0 1 2 3 4 5
  | 3 => faces 0 1 2 3 4 5
  | 4 => faces 5 4 2 3 0 1
  | 5 => faces 4 5 2 3 1 0
  | 6 => faces 0 1 5 4 2 3
  | _ => faces 0 1 4 5 3 2

/-- The 24 possible relative rotations. Indices 0–11 preserve cyclic order
of the unsigned coordinate axes. Indices 12–23 reverse it. -/
def act (r : Spin) : Face → Face :=
  match r.val with
  | 0 => faces 0 1 2 3 4 5
  | 1 => faces 5 4 1 0 2 3
  | 2 => faces 5 4 0 1 3 2
  | 3 => faces 3 2 5 4 0 1
  | 4 => faces 3 2 4 5 1 0
  | 5 => faces 1 0 3 2 4 5
  | 6 => faces 1 0 2 3 5 4
  | 7 => faces 0 1 3 2 5 4
  | 8 => faces 2 3 5 4 1 0
  | 9 => faces 2 3 4 5 0 1
  | 10 => faces 4 5 1 0 3 2
  | 11 => faces 4 5 0 1 2 3
  | 12 => faces 5 4 3 2 1 0
  | 13 => faces 5 4 2 3 0 1
  | 14 => faces 3 2 1 0 5 4
  | 15 => faces 3 2 0 1 4 5
  | 16 => faces 1 0 5 4 3 2
  | 17 => faces 1 0 4 5 2 3
  | 18 => faces 0 1 5 4 2 3
  | 19 => faces 0 1 4 5 3 2
  | 20 => faces 2 3 1 0 4 5
  | 21 => faces 2 3 0 1 5 4
  | 22 => faces 4 5 3 2 0 1
  | _ => faces 4 5 2 3 1 0

/-- The new relative rotation after a turn. Five bits per entry. -/
def updateCode (m : Turn) : ℕ :=
  match m.val with
  | 0 => 9422527815348416349818517676573229
  | 1 => 256096254659918964139734360350248535
  | 2 => 344072073071113317001430699928665554
  | 3 => 170506889133625790136032113321236115
  | 4 => 6938212140102036802522185236764109
  | 5 => 258410743568584075194452052142538391
  | 6 => 470278099141449516519202888103703954
  | _ => 429998769989699386737964130413031859

def updateSpin (m : Turn) (r : Spin) : Spin :=
  Fin.ofNat 24 ((updateCode m >>> (5 * r.val)) % 32)

def parity (r : Spin) : ℤ := if r.val < 12 then 0 else 1

theorem reverse_first :
    ∀ (m : Turn) (a : Face), firstBack (reverseTurn m) (firstBack m a) = a ∧
      firstBack m (firstBack (reverseTurn m) a) = a := by decide +kernel

theorem reverse_second :
    ∀ (m : Turn) (a : Face), secondBack (reverseTurn m) (secondBack m a) = a ∧
      secondBack m (secondBack (reverseTurn m) a) = a := by decide +kernel

theorem act_zero : ∀ a : Face, act 0 a = a := by decide +kernel

theorem act_faithful :
    ∀ r : Spin, act r 0 = 0 → act r 2 = 2 → act r 4 = 4 → r = 0 := by decide +kernel

theorem axis_parity :
    ∀ r : Spin, parity r = if ((act r 0).val / 2 + 1) % 3 = (act r 2).val / 2
      then 0 else 1 := by decide +kernel

theorem flip_parity : ∀ m r, parity (updateSpin m r) = 1 - parity r := by decide +kernel

theorem reverse_update :
    ∀ m r, updateSpin m (updateSpin (reverseTurn m) r) = r := by decide +kernel

set_option maxHeartbeats 1500000 in
theorem physical_update :
    ∀ m r a, firstBack m (act (updateSpin m r) a) = act r (secondBack m a) := by
  decide +kernel

end Dice

namespace Dice

/-!
Each cell of the table stores a two-bit correction for each of the 24 spins.
A correction k means a shortest play uses D - 1 + 2k turns. Entries for
collisions and unwinnable combinations are ignored.
-/

def rowMask0 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 70368744177664
  | 9 => 5326081
  | 10 => 164193663713280
  | 11 => 5326081
  | 12 => 70368744177664
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask1 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 4096
  | 9 => 92380736782336
  | 10 => 5596500
  | 11 => 92380736782336
  | 12 => 4096
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask2 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 67108864
  | 9 => 283732
  | 10 => 23456309575680
  | 11 => 283732
  | 12 => 67108864
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask3 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 19036452683776
  | 10 => 5588310
  | 11 => 19036452683776
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask4 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 70643622084608
  | 9 => 5326081
  | 10 => 164193663713280
  | 11 => 5326081
  | 12 => 70437463654400
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask5 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 70368744177664
  | 8 => 1052928
  | 9 => 92380736782336
  | 10 => 5596500
  | 11 => 92380736782336
  | 12 => 4263936
  | 13 => 70368744177664
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask6 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 4096
  | 8 => 21810380800
  | 9 => 283732
  | 10 => 23456309575680
  | 11 => 283732
  | 12 => 4419588456448
  | 13 => 4096
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask7 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 274877906944
  | 6 => 16384
  | 7 => 69055021056
  | 8 => 262229
  | 9 => 23434499194880
  | 10 => 5604694
  | 11 => 19036721119232
  | 12 => 262229
  | 13 => 4672991526912
  | 14 => 16384
  | 15 => 68719476736
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask8 (y : ℕ) : ℕ :=
  match y with
  | 0 => 274877906944
  | 1 => 16384
  | 2 => 68719476736
  | 3 => 1
  | 4 => 70643622084608
  | 5 => 1065216
  | 6 => 17661190733824
  | 7 => 4259909
  | 8 => 76211040550912
  | 9 => 5588242
  | 10 => 182129463918592
  | 11 => 5326150
  | 12 => 71813262475264
  | 13 => 1310993
  | 14 => 22265127239680
  | 15 => 4276224
  | 16 => 70437463654400
  | 17 => 1
  | 18 => 274877906944
  | 19 => 16384
  | _ => 68719476736

def rowMask9 (y : ℕ) : ℕ :=
  match y with
  | 0 => 1316113
  | 1 => 22286870511616
  | 2 => 4281412
  | 3 => 71559590969344
  | 4 => 1316113
  | 5 => 22286870511616
  | 6 => 4281412
  | 7 => 75957637480448
  | 8 => 5575954
  | 9 => 168797868654592
  | 10 => 10938964
  | 11 => 163987773718528
  | 12 => 5313862
  | 13 => 71766017835008
  | 14 => 1332496
  | 15 => 22080712081408
  | 16 => 4265029
  | 17 => 71765749399552
  | 18 => 1332496
  | 19 => 22080712081408
  | _ => 4265029

def rowMask10 (y : ℕ) : ℕ :=
  match y with
  | 0 => 94031145074688
  | 1 => 5608788
  | 2 => 93618828214272
  | 3 => 5576022
  | 4 => 94031145074688
  | 5 => 5608788
  | 6 => 93618828214272
  | 7 => 5580118
  | 8 => 164421431197696
  | 9 => 6928996
  | 10 => 0
  | 11 => 9877912
  | 12 => 164009114337280
  | 13 => 5580118
  | 14 => 94031145074688
  | 15 => 5608788
  | 16 => 93618828214272
  | 17 => 5576022
  | 18 => 94031145074688
  | 19 => 5608788
  | _ => 93618828214272

def rowMask11 (y : ℕ) : ℕ :=
  match y with
  | 0 => 1316113
  | 1 => 22286870511616
  | 2 => 4281412
  | 3 => 71559590969344
  | 4 => 1316113
  | 5 => 22286870511616
  | 6 => 4281412
  | 7 => 71559859404800
  | 8 => 1316182
  | 9 => 23662736441344
  | 10 => 5892520
  | 11 => 27648197656576
  | 12 => 4527190
  | 13 => 76163795910656
  | 14 => 1332496
  | 15 => 22080712081408
  | 16 => 4265029
  | 17 => 71765749399552
  | 18 => 1332496
  | 19 => 22080712081408
  | _ => 4265029

def rowMask12 (y : ℕ) : ℕ :=
  match y with
  | 0 => 274877906944
  | 1 => 16384
  | 2 => 68719476736
  | 3 => 1
  | 4 => 274945015808
  | 5 => 278544
  | 6 => 22058968809472
  | 7 => 4259909
  | 8 => 71813262475264
  | 9 => 1328470
  | 10 => 41392109780992
  | 11 => 4539478
  | 12 => 76211040550912
  | 13 => 1310993
  | 14 => 17867349164032
  | 15 => 16452
  | 16 => 68786585600
  | 17 => 1
  | 18 => 274877906944
  | 19 => 16384
  | _ => 68719476736

def rowMask13 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 274877906944
  | 6 => 16384
  | 7 => 74835510165504
  | 8 => 5308673
  | 9 => 89405398188032
  | 10 => 5604694
  | 11 => 93803176263680
  | 12 => 5308673
  | 13 => 70643890520064
  | 14 => 16384
  | 15 => 68719476736
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask14 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 4096
  | 8 => 74788265525248
  | 9 => 5330176
  | 10 => 164193663713280
  | 11 => 5330176
  | 12 => 70390487449600
  | 13 => 4096
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask15 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 67108864
  | 8 => 266256
  | 9 => 22012059713536
  | 10 => 5596500
  | 11 => 22012059713536
  | 12 => 4164
  | 13 => 67108864
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask16 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 1
  | 8 => 274945015808
  | 9 => 279637
  | 10 => 23456309575680
  | 11 => 279637
  | 12 => 68786585600
  | 13 => 1
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask17 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 89405129752576
  | 10 => 5588310
  | 11 => 89405129752576
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask18 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 70368744177664
  | 9 => 5330176
  | 10 => 164193663713280
  | 11 => 5330176
  | 12 => 70368744177664
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask19 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 4096
  | 9 => 22012059713536
  | 10 => 5596500
  | 11 => 22012059713536
  | 12 => 4096
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def rowMask20 (y : ℕ) : ℕ :=
  match y with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 67108864
  | 9 => 279637
  | 10 => 23456309575680
  | 11 => 279637
  | 12 => 67108864
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | _ => 0

def packed (x y : ℕ) : ℕ :=
  match x with
  | 0 => rowMask0 y
  | 1 => rowMask1 y
  | 2 => rowMask2 y
  | 3 => rowMask3 y
  | 4 => rowMask4 y
  | 5 => rowMask5 y
  | 6 => rowMask6 y
  | 7 => rowMask7 y
  | 8 => rowMask8 y
  | 9 => rowMask9 y
  | 10 => rowMask10 y
  | 11 => rowMask11 y
  | 12 => rowMask12 y
  | 13 => rowMask13 y
  | 14 => rowMask14 y
  | 15 => rowMask15 y
  | 16 => rowMask16 y
  | 17 => rowMask17 y
  | 18 => rowMask18 y
  | 19 => rowMask19 y
  | _ => rowMask20 y

/-- Preserve the sign and residue modulo four in the periodic tails. -/
def fold (b z : ℤ) : ℤ :=
  if b ≤ z then b + (z - b) % 4 else
  if z ≤ -b then -(b + (-z - b) % 4) else z

def band (z : ℤ) : ℕ := (fold 7 z + 10).toNat

def delay (x y : ℤ) (r : Spin) : ℕ :=
  (packed (band x) (band y) >>> (2 * r.val)) % 4

def distance (x y : ℤ) : ℤ := |x| + |y|

def compatible (x y : ℤ) (r : Spin) : Prop :=
  (distance x y + parity r) % 2 = 1

def score (x y : ℤ) (r : Spin) : ℤ := distance x y - 1 + 2 * (delay x y r : ℤ)

instance (x y : ℤ) (r : Spin) : Decidable (compatible x y r) := by
  unfold compatible
  infer_instance

end Dice

namespace Dice

def turnFirst (m : Turn) : Equiv.Perm Face where
  toFun := firstBack m
  invFun := firstBack (reverseTurn m)
  left_inv := fun a => (reverse_first m a).1
  right_inv := fun a => (reverse_first m a).2

def turnSecond (m : Turn) : Equiv.Perm Face where
  toFun := secondBack m
  invFun := secondBack (reverseTurn m)
  left_inv := fun a => (reverse_second m a).1
  right_inv := fun a => (reverse_second m a).2

/-- A board modulo simultaneous translation of both dice. A label is a
bijection from the six world directions to six distinct face numbers. -/
structure Board where
  x : ℤ
  y : ℤ
  first : Labels
  second : Labels

def Board.clear (s : Board) : Prop := 0 < distance s.x s.y

def Board.win (s : Board) : Prop :=
  distance s.x s.y = 1 ∧ s.first = s.second

def Board.roll (s : Board) (m : Turn) : Board where
  x := s.x - dx m
  y := s.y - dy m
  first := (turnFirst m).trans s.first
  second := (turnSecond m).trans s.second

/-- A play of exactly n non-colliding turns ending with all matching labels
pointing the same way and the dice in adjacent squares. -/
inductive Play : Board → ℕ → Prop where
  | done {s : Board} (h : s.win) : Play s 0
  | step {s : Board} {n : ℕ} (m : Turn) (hc : (s.roll m).clear)
      (p : Play (s.roll m) n) : Play s (n + 1)

def Matches (s : Board) (r : Spin) : Prop :=
  ∀ a : Face, s.second a = s.first (act r a)

/-- The test uses only 24 comparisons of six face labels and the parity of
the Manhattan displacement. Failure covers differing handedness as well. -/
def Eligible (s : Board) : Prop :=
  ∃ r : Spin, Matches s r ∧ compatible s.x s.y r

instance (s : Board) (r : Spin) : Decidable (Matches s r) := by
  unfold Matches
  infer_instance

instance (s : Board) : Decidable (Eligible s) := by
  unfold Eligible
  infer_instance

theorem matches_roll (s : Board) (r : Spin) (m : Turn) :
    Matches (s.roll m) (updateSpin m r) ↔ Matches s r := by
  constructor
  · intro h a
    have he := h (secondBack (reverseTurn m) a)
    change s.second (secondBack m _) = s.first (firstBack m (act _ _)) at he
    rwa [physical_update, (reverse_second m a).2] at he
  · intro h a
    change s.second (secondBack m a) = s.first (firstBack m (act _ _))
    rw [physical_update]
    exact h _

theorem distance_change (x y : ℤ) (m : Turn) :
    distance (x - dx m) (y - dy m) = distance x y - 1 ∨
    distance (x - dx m) (y - dy m) = distance x y + 1 := by
  have hd : ∀ a : Turn, (dx a = 0 ∧ (dy a = 1 ∨ dy a = -1)) ∨
      (dy a = 0 ∧ (dx a = 1 ∨ dx a = -1)) := by decide +kernel
  rcases hd m with ⟨he, he' | he'⟩ | ⟨he, he' | he'⟩ <;>
    simp only [distance, he, he', abs_eq_max_neg] <;> omega

theorem compatible_roll (x y : ℤ) (r : Spin) (m : Turn) :
    compatible (x - dx m) (y - dy m) (updateSpin m r) ↔ compatible x y r := by
  unfold compatible
  rw [flip_parity]
  rcases distance_change x y m with h | h <;> rw [h] <;> omega

theorem eligible_roll (s : Board) (m : Turn) : Eligible (s.roll m) ↔ Eligible s := by
  constructor
  · rintro ⟨r, hr, hp⟩
    let q := updateSpin (reverseTurn m) r
    have hq : updateSpin m q = r := reverse_update _ _
    refine ⟨q, (matches_roll s q m).mp ?_, (compatible_roll _ _ q m).mp ?_⟩
    · rwa [hq]
    · rw [hq]
      exact hp
  · rintro ⟨r, hr, hp⟩
    exact ⟨_, (matches_roll _ _ _).mpr hr, (compatible_roll _ _ _ _).mpr hp⟩

theorem eligible_of_play {s : Board} {n : ℕ} (h : Play s n) : Eligible s := by
  induction h with
  | @done s hs =>
    refine ⟨0, ?_, ?_⟩
    · intro a
      rw [act_zero, hs.2]
    · unfold compatible
      rw [hs.1]
      decide
  | step m _ _ ih => exact (eligible_roll _ m).mp ih

theorem win_iff {s : Board} {r : Spin} (hr : Matches s r) :
    s.win ↔ distance s.x s.y = 1 ∧ r = 0 := by
  constructor
  · rintro ⟨h, he⟩
    have hf (a : Face) : act r a = a := by
      apply s.first.injective
      rw [← hr, he]
    exact ⟨h, act_faithful r (hf 0) (hf 2) (hf 4)⟩
  · rintro ⟨h, rfl⟩
    refine ⟨h, Equiv.ext fun a => ?_⟩
    rw [hr, act_zero]

end Dice

namespace Dice

/-- The extra layer at magnitude 11 records what the immediate neighbors of
the periodic representatives see. -/
def sample (z : ℤ) : ℤ := fold 8 z

theorem sample_bound (z : ℤ) : -11 ≤ sample z ∧ sample z ≤ 11 := by
  unfold sample fold
  split_ifs <;> omega

theorem sample_parity (z : ℤ) : |z| % 2 = |sample z| % 2 := by
  unfold sample fold
  split_ifs <;> simp [abs_eq_max_neg] <;> omega

theorem sample_small (z : ℤ) : (|z| = 0 ↔ |sample z| = 0) ∧ (|z| = 1 ↔ |sample z| = 1) := by
  unfold sample fold
  split_ifs <;> simp [abs_eq_max_neg] <;> omega

theorem sample_distance (x y : ℤ) :
    (0 < distance x y ↔ 0 < distance (sample x) (sample y)) ∧
    (distance x y = 1 ↔ distance (sample x) (sample y) = 1) := by
  have h1 := sample_small x
  have h2 := sample_small y
  have hx := abs_nonneg x
  have hy := abs_nonneg y
  have hx' := abs_nonneg (sample x)
  have hy' := abs_nonneg (sample y)
  unfold distance
  omega

theorem sample_compatible (x y : ℤ) (r : Spin) :
    compatible x y r ↔ compatible (sample x) (sample y) r := by
  have h1 := sample_parity x
  have h2 := sample_parity y
  unfold compatible distance
  omega

theorem sample_band (z a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) :
    band (z - a) = band (sample z - a) := by
  unfold band sample fold
  split_ifs <;> omega

theorem sample_change (z a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) :
    |z - a| - |z| = |sample z - a| - |sample z| := by
  unfold sample fold
  split_ifs <;> simp [abs_eq_max_neg] <;> omega

theorem sample_positive (z a : ℤ) (ha : -1 ≤ a ∧ a ≤ 1) :
    |z - a| = 0 ↔ |sample z - a| = 0 := by
  unfold sample fold
  split_ifs <;> simp [abs_eq_max_neg] <;> omega

theorem move_unit : ∀ m : Turn, -1 ≤ dx m ∧ dx m ≤ 1 ∧ -1 ≤ dy m ∧ dy m ≤ 1 := by
  decide +kernel

theorem sample_next (x y : ℤ) (m : Turn) :
    0 < distance (x - dx m) (y - dy m) ↔
      0 < distance (sample x - dx m) (sample y - dy m) := by
  obtain ⟨hx, hx', hy, hy'⟩ := move_unit m
  have h1 := sample_positive x _ ⟨hx,hx'⟩
  have h2 := sample_positive y _ ⟨hy,hy'⟩
  have h3 := abs_nonneg (x - dx m)
  have h4 := abs_nonneg (y - dy m)
  have h5 := abs_nonneg (sample x - dx m)
  have h6 := abs_nonneg (sample y - dy m)
  unfold distance
  omega

theorem sample_delta (x y : ℤ) (m : Turn) (r : Spin) :
    score x y r - score (x - dx m) (y - dy m) (updateSpin m r) =
    score (sample x) (sample y) r -
      score (sample x - dx m) (sample y - dy m) (updateSpin m r) := by
  obtain ⟨hx, hx', hy, hy'⟩ := move_unit m
  have h1 := sample_change x _ ⟨hx,hx'⟩
  have h2 := sample_change y _ ⟨hy,hy'⟩
  have h3 (z : ℤ) : band z = band (sample z) := by
    simpa only [sub_zero] using sample_band z 0 (by decide)
  unfold score distance delay
  rw [sample_band _ _ ⟨hx,hx'⟩, sample_band _ _ ⟨hy,hy'⟩, h3 x, h3 y]
  omega

end Dice

namespace Dice

def after (x y : ℤ) (m : Turn) : ℤ := distance (x - dx m) (y - dy m)
def nextScore (x y : ℤ) (r : Spin) (m : Turn) : ℤ :=
  score (x - dx m) (y - dy m) (updateSpin m r)

/-- The finite rule to check at one displacement. The first clause certifies a
lower bound for every legal continuation. The second provides a matching turn. -/
def Bellman (x y : ℤ) : Prop :=
  ∀ r : Spin, compatible x y r → 0 < distance x y →
    (∀ m : Turn, 0 < after x y m → score x y r ≤ nextScore x y r m + 1) ∧
    ((distance x y = 1 ∧ r = 0) ∨
      ∃ m : Turn, 0 < after x y m ∧ score x y r = nextScore x y r m + 1)

instance (x y : ℤ) : Decidable (Bellman x y) := by
  unfold Bellman
  infer_instance

-- Separate rows allow independent kernel checks with bounded memory.
set_option maxHeartbeats 3000000 in
private theorem row00 : ∀ y : Fin 23, Bellman ((0 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row01 : ∀ y : Fin 23, Bellman ((1 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row02 : ∀ y : Fin 23, Bellman ((2 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row03 : ∀ y : Fin 23, Bellman ((3 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row04 : ∀ y : Fin 23, Bellman ((4 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row05 : ∀ y : Fin 23, Bellman ((5 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row06 : ∀ y : Fin 23, Bellman ((6 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row07 : ∀ y : Fin 23, Bellman ((7 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row08 : ∀ y : Fin 23, Bellman ((8 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row09 : ∀ y : Fin 23, Bellman ((9 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row10 : ∀ y : Fin 23, Bellman ((10 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row11 : ∀ y : Fin 23, Bellman ((11 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row12 : ∀ y : Fin 23, Bellman ((12 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row13 : ∀ y : Fin 23, Bellman ((13 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row14 : ∀ y : Fin 23, Bellman ((14 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row15 : ∀ y : Fin 23, Bellman ((15 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row16 : ∀ y : Fin 23, Bellman ((16 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row17 : ∀ y : Fin 23, Bellman ((17 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row18 : ∀ y : Fin 23, Bellman ((18 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row19 : ∀ y : Fin 23, Bellman ((19 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row20 : ∀ y : Fin 23, Bellman ((20 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row21 : ∀ y : Fin 23, Bellman ((21 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
private theorem row22 : ∀ y : Fin 23, Bellman ((22 : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

theorem window : ∀ x y : Fin 23, Bellman ((x.val : ℤ) - 11) ((y.val : ℤ) - 11) := by
  intro x
  fin_cases x
  · exact row00
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
  · exact row15
  · exact row16
  · exact row17
  · exact row18
  · exact row19
  · exact row20
  · exact row21
  · exact row22

end Dice

namespace Dice

/-- The verified finite table applies unchanged to the full infinite board.
The sample displacement preserves both legality and score differences for
every possible turn, including at the ends of the periodic intervals. -/
theorem global_bellman (x y : ℤ) : Bellman x y := by
  let index (z : ℤ) : Fin 23 := ⟨(sample z + 11).toNat, by
    have := sample_bound z
    omega⟩
  have hx (z : ℤ) : ((index z).val : ℤ) - 11 = sample z := by
    have := sample_bound z
    simp only [index]
    omega
  have hw := window (index x) (index y)
  rw [hx, hx] at hw
  intro r hr hc
  obtain ⟨hl, hu⟩ := hw r ((sample_compatible _ _ _).mp hr) ((sample_distance _ _).1.mp hc)
  constructor
  · intro m hm
    have h := hl m ((sample_next x y m).mp hm)
    have hd := sample_delta x y m r
    unfold nextScore at *
    omega
  · rcases hu with ⟨hd, hz⟩ | ⟨m, hm, he⟩
    · exact .inl ⟨(sample_distance _ _).2.mpr hd, hz⟩
    · refine .inr ⟨m, (sample_next _ _ _).mpr hm, ?_⟩
      have hd := sample_delta x y m r
      unfold nextScore at *
      omega

theorem score_nonneg {x y : ℤ} (hc : 0 < distance x y) (r : Spin) :
    0 ≤ score x y r := by
  unfold score
  omega

theorem goal_score {x y : ℤ} (hd : distance x y = 1) : score x y 0 = 0 := by
  have hx : x = 0 ∧ (y = 1 ∨ y = -1) ∨ y = 0 ∧ (x = 1 ∨ x = -1) := by
    simp only [distance, abs_eq_max_neg] at hd
    omega
  rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide +kernel

theorem lower_bound {s : Board} {n : ℕ} {r : Spin} (p : Play s n) (hc : s.clear)
    (hr : Matches s r) (hp : compatible s.x s.y r) : score s.x s.y r ≤ (n : ℤ) := by
  induction p generalizing r with
  | @done s hw =>
    obtain ⟨hd, rfl⟩ := (win_iff hr).mp hw
    rw [goal_score hd, Nat.cast_zero]
  | @step s n m hm p ih =>
    have h := (global_bellman s.x s.y r hp hc).1 m hm
    have hi : nextScore s.x s.y r m ≤ (n : ℤ) :=
      ih hm ((matches_roll _ _ _).mpr hr) ((compatible_roll _ _ _ _).mpr hp)
    omega

theorem attain {s : Board} {r : Spin} (hc : s.clear) (hr : Matches s r)
    (hp : compatible s.x s.y r) (n : ℕ) (he : score s.x s.y r = (n : ℤ)) :
    Play s n := by
  induction n generalizing s r with
  | zero =>
    apply Play.done
    rcases (global_bellman s.x s.y r hp hc).2 with h | ⟨m, hm, he'⟩
    · exact (win_iff hr).mpr h
    · have hn : 0 ≤ nextScore s.x s.y r m := score_nonneg hm _
      omega
  | succ n ih =>
    rcases (global_bellman s.x s.y r hp hc).2 with ⟨hd, rfl⟩ | ⟨m, hm, he'⟩
    · rw [goal_score hd] at he
      omega
    · refine Play.step m hm (ih hm ((matches_roll _ _ _).mpr hr)
        ((compatible_roll _ _ _ _).mpr hp) ?_)
      change nextScore s.x s.y r m = (n : ℤ)
      omega

/-- A sharp minimum for each fully specified starting configuration. -/
theorem optimum {s : Board} {r : Spin} (hc : s.clear) (hr : Matches s r)
    (hp : compatible s.x s.y r) :
    Play s (score s.x s.y r).toNat ∧
      ∀ n, Play s n → (score s.x s.y r).toNat ≤ n := by
  refine ⟨attain hc hr hp _ (Int.toNat_of_nonneg (score_nonneg hc r)).symm, ?_⟩
  intro n h
  have := lower_bound h hc hr hp
  omega

/-- Both directions of the impossibility test for arbitrary starting positions
and face assignments. -/
theorem can_align_iff (s : Board) (hc : s.clear) : (∃ n, Play s n) ↔ Eligible s := by
  constructor
  · rintro ⟨_, h⟩
    exact eligible_of_play h
  · rintro ⟨r, hr, hp⟩
    exact ⟨_, (optimum hc hr hp).1⟩

theorem sharp_upper {s : Board} (hc : s.clear) (he : Eligible s) :
    ∃ n, Play s n ∧ (n : ℤ) ≤ distance s.x s.y + 5 := by
  obtain ⟨r, hr, hp⟩ := he
  refine ⟨_, (optimum hc hr hp).1, ?_⟩
  have hd : delay s.x s.y r < 4 := Nat.mod_lt _ (by decide)
  have hn := score_nonneg hc r
  unfold score at *
  omega

/-- At unit separation the second die is a half-turn about the line through
the two centers from the first. Six turns are necessary even with both mobile. -/
def sharpBoard : Board where
  x := 1
  y := 0
  first := Equiv.refl _
  second := ⟨act 7, act 7, by intro a; fin_cases a <;> decide,
    by intro a; fin_cases a <;> decide⟩

theorem sharp_example :
    sharpBoard.clear ∧ distance sharpBoard.x sharpBoard.y = 1 ∧
    Play sharpBoard 6 ∧ ∀ n, Play sharpBoard n → 6 ≤ n := by
  have hc : sharpBoard.clear := by unfold Board.clear; decide
  have hr : Matches sharpBoard 7 := fun _ => rfl
  have hp : compatible sharpBoard.x sharpBoard.y 7 := by decide
  have he : (score sharpBoard.x sharpBoard.y 7).toNat = 6 := by decide +kernel
  refine ⟨hc, by decide, ?_⟩
  rw [← he]
  exact optimum hc hr hp

end Dice

namespace Dice

/-- A list is a legal solution if each turn avoids a collision and its last
position satisfies the original six-face winning condition. -/
def Completes (s : Board) : List Turn → Prop
  | [] => s.win
  | m :: ms => (s.roll m).clear ∧ Completes (s.roll m) ms

theorem play_of_list {s : Board} {ms : List Turn} (h : Completes s ms) :
    Play s ms.length := by
  induction ms generalizing s with
  | nil => exact Play.done h
  | cons m ms ih => exact Play.step m h.1 (ih h.2)

def eligibleSpin (s : Board) : Option Spin :=
  (List.finRange 24).find? fun r => decide (Matches s r ∧ compatible s.x s.y r)

def Descends (s : Board) (r : Spin) (m : Turn) : Prop :=
  0 < after s.x s.y m ∧ score s.x s.y r = nextScore s.x s.y r m + 1

instance (s : Board) (r : Spin) (m : Turn) : Decidable (Descends s r m) := by
  unfold Descends
  infer_instance

def bestTurn (s : Board) (r : Spin) : Turn :=
  ((List.finRange 8).find? fun m => decide (Descends s r m)).getD 0

theorem bestTurn_spec {s : Board} {r : Spin} (hc : s.clear) (hp : compatible s.x s.y r)
    (he : 0 < score s.x s.y r) : Descends s r (bestTurn s r) := by
  rcases (global_bellman s.x s.y r hp hc).2 with ⟨hd, rfl⟩ | ⟨m, hm⟩
  · rw [goal_score hd] at he
    omega
  unfold bestTurn
  cases hg : (List.finRange 8).find? (fun m => decide (Descends s r m)) with
  | none =>
    have ht := List.find?_eq_none.mp hg m (List.mem_finRange _)
    exact (ht (decide_eq_true (show Descends s r m from hm))).elim
  | some a =>
    have hh := List.find?_some hg
    exact of_decide_eq_true hh

def route (s : Board) (r : Spin) : ℕ → List Turn
  | 0 => []
  | n + 1 =>
    let m := bestTurn s r
    m :: route (s.roll m) (updateSpin m r) n

theorem route_spec {s : Board} {r : Spin} (hc : s.clear) (hr : Matches s r)
    (hp : compatible s.x s.y r) (n : ℕ) (he : score s.x s.y r = (n : ℤ)) :
    Completes s (route s r n) ∧ (route s r n).length = n := by
  induction n generalizing s r with
  | zero =>
    have h := attain hc hr hp 0 he
    cases h with
    | done hw => exact ⟨hw, rfl⟩
  | succ n ih =>
    let m := bestTurn s r
    obtain ⟨hm, hscore⟩ := bestTurn_spec hc hp (by omega)
    have hn : nextScore s.x s.y r m = (n : ℤ) := by unfold m; omega
    obtain ⟨hc', hl⟩ := ih (s := s.roll m) (r := updateSpin m r) hm
      ((matches_roll _ _ _).mpr hr) ((compatible_roll _ _ _ _).mpr hp) hn
    exact ⟨⟨hm, hc'⟩, congrArg Nat.succ hl⟩

/-- An executable solver on the unbounded board. -/
def solve (s : Board) : Option (List Turn) :=
  (eligibleSpin s).map fun r => route s r (score s.x s.y r).toNat

theorem solve_spec (s : Board) (hc : s.clear) :
    match solve s with
    | none => ¬∃ n, Play s n
    | some ms => Completes s ms ∧ ∀ n, Play s n → ms.length ≤ n := by
  unfold solve
  cases h : eligibleSpin s with
  | none =>
    change ¬∃ n, Play s n
    rintro ⟨n, hn⟩
    obtain ⟨r, hr, hp⟩ := eligible_of_play hn
    unfold eligibleSpin at h
    exact List.find?_eq_none.mp h r (List.mem_finRange _)
      (decide_eq_true (And.intro hr hp))
  | some r =>
    unfold eligibleSpin at h
    have hh := List.find?_some h
    obtain ⟨hr, hp⟩ : Matches s r ∧ compatible s.x s.y r := of_decide_eq_true hh
    obtain ⟨hw, he⟩ := route_spec hc hr hp _
      (Int.toNat_of_nonneg (score_nonneg hc r)).symm
    exact ⟨hw, fun n hn => he.trans_le ((optimum hc hr hp).2 n hn)⟩

end Dice

namespace Dice

/-- Worst correction over all solvable pairs of face assignments, in units
of two turns. It depends only on the absolute coordinate separations. -/
def peak (x y : ℤ) : ℕ :=
  let a := max |x| |y|
  let b := min |x| |y|
  if a = 1 ∧ b = 0 then 3 else
  if b = 0 ∨ (b = 1 ∧ a ≤ 2) then 2 else
  if b ≤ 2 ∨ (b = 3 ∧ a ≤ 6) then 1 else 0

def PeakAt (x y : ℤ) : Prop :=
  0 < distance x y →
  (∀ r, compatible x y r → delay x y r ≤ peak x y) ∧
  ∃ r, compatible x y r ∧ delay x y r = peak x y

instance (x y : ℤ) : Decidable (PeakAt x y) := by
  unfold PeakAt
  infer_instance

set_option maxHeartbeats 8000000 in
theorem peak_window : ∀ x y : Fin 23, PeakAt ((x.val : ℤ) - 11) ((y.val : ℤ) - 11) := by
  decide +kernel

theorem sample_peak (x y : ℤ) : peak (sample x) (sample y) = peak x y := by
  have hs (z : ℤ) : |sample z| = |z| ∨ (7 < |sample z| ∧ 7 < |z|) := by
    unfold sample fold
    split_ifs <;> simp [abs_eq_max_neg] <;> omega
  have hx := hs x
  have hy := hs y
  have h1 : (max |sample x| |sample y| = 1 ∧ min |sample x| |sample y| = 0) ↔
      max |x| |y| = 1 ∧ min |x| |y| = 0 := by omega
  have h2 : (min |sample x| |sample y| = 0 ∨
      (min |sample x| |sample y| = 1 ∧ max |sample x| |sample y| ≤ 2)) ↔
      min |x| |y| = 0 ∨ (min |x| |y| = 1 ∧ max |x| |y| ≤ 2) := by omega
  have h3 : (min |sample x| |sample y| ≤ 2 ∨
      (min |sample x| |sample y| = 3 ∧ max |sample x| |sample y| ≤ 6)) ↔
      min |x| |y| ≤ 2 ∨ (min |x| |y| = 3 ∧ max |x| |y| ≤ 6) := by omega
  simp only [peak, h1, h2, h3]

theorem sample_delay (x y : ℤ) (r : Spin) : delay (sample x) (sample y) r = delay x y r := by
  have h (z : ℤ) : band z = band (sample z) := by
    simpa only [sub_zero] using sample_band z 0 (by decide)
  unfold delay
  rw [← h, ← h]

theorem global_peak (x y : ℤ) : PeakAt x y := by
  let index (z : ℤ) : Fin 23 := ⟨(sample z + 11).toNat, by
    have := sample_bound z
    omega⟩
  have hx (z : ℤ) : ((index z).val : ℤ) - 11 = sample z := by
    have := sample_bound z
    simp only [index]
    omega
  have hw := peak_window (index x) (index y)
  rw [hx, hx] at hw
  intro hd
  obtain ⟨hu, r, hr, he⟩ := hw ((sample_distance _ _).1.mp hd)
  refine ⟨fun q hq => ?_, r, (sample_compatible _ _ _).mpr hr, ?_⟩
  · simpa only [sample_delay, sample_peak] using hu q ((sample_compatible _ _ _).mp hq)
  · simpa only [sample_delay, sample_peak] using he

def inverseSpin (r : Spin) : Spin :=
  match r.val with
  | 0 => 0
  | 1 => 4
  | 2 => 8
  | 3 => 10
  | 4 => 1
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 2
  | 9 => 11
  | 10 => 3
  | 11 => 9
  | 12 => 12
  | 13 => 23
  | 14 => 14
  | 15 => 20
  | 16 => 16
  | 17 => 17
  | 18 => 19
  | 19 => 18
  | 20 => 15
  | 21 => 21
  | 22 => 22
  | _ => 13

theorem inverse_act :
    ∀ (r : Spin) (a : Face),
      act (inverseSpin r) (act r a) = a ∧ act r (act (inverseSpin r) a) = a := by
  decide +kernel

def oriented (x y : ℤ) (r : Spin) : Board where
  x := x
  y := y
  first := Equiv.refl _
  second := ⟨act r, act (inverseSpin r), fun a => (inverse_act r a).1,
    fun a => (inverse_act r a).2⟩

/-- A pointwise sharp bound, for every possible displacement. The second
clause constructs a solvable board on which the bound is attained. -/
theorem worst_case (x y : ℤ) (hc : 0 < distance x y) :
    (∀ s : Board, s.x = x → s.y = y → Eligible s →
      ∃ n, Play s n ∧ (n : ℤ) ≤ distance x y - 1 + 2 * (peak x y : ℤ)) ∧
    (∃ s : Board, s.x = x ∧ s.y = y ∧ Eligible s ∧
      ∀ n, Play s n → distance x y - 1 + 2 * (peak x y : ℤ) ≤ (n : ℤ)) := by
  obtain ⟨hu, r, hr, he⟩ := global_peak x y hc
  constructor
  · rintro s rfl rfl ⟨q, hq, hp⟩
    obtain ⟨hn, _⟩ := optimum hc hq hp
    have h := hu q hp
    have hn' := score_nonneg hc q
    refine ⟨_, hn, ?_⟩
    unfold score at *
    omega
  · let s := oriented x y r
    have hm : Matches s r := fun _ => rfl
    refine ⟨s, rfl, rfl, ⟨r, hm, hr⟩, ?_⟩
    intro n hn
    have hl := lower_bound hn (show s.clear from hc) hm hr
    dsimp only [s, oriented, score] at hl
    rwa [he] at hl

theorem band_period (z : ℤ) (h : 7 ≤ |z|) :
    band (if z < 0 then z - 4 else z + 4) = band z := by
  simp only [abs_eq_max_neg] at h
  unfold band fold
  split_ifs <;> omega

theorem period (x y : ℤ) (r : Spin) :
    (7 ≤ |x| → delay (if x < 0 then x - 4 else x + 4) y r = delay x y r) ∧
    (7 ≤ |y| → delay x (if y < 0 then y - 4 else y + 4) r = delay x y r) := by
  constructor <;> intro h <;> unfold delay <;> rw [band_period _ h]

theorem threshold_sharp :
    compatible 6 2 18 ∧ compatible 10 2 18 ∧ delay 6 2 18 = 1 ∧ delay 10 2 18 = 0 := by
  decide +kernel

end Dice

/-! A stronger sufficiency statement for Math Stack Exchange 5158194.
The second die can be kept still for the entire play. -/
namespace Dice

def Stay (ms : List Turn) : Prop := ∀ m ∈ ms, m.val < 4

instance (ms : List Turn) : Decidable (Stay ms) := by
  unfold Stay
  infer_instance

/-- Check a proposed finishing list in the relative-coordinate model. -/
def checkFinish (x y : ℤ) (r : Spin) : List Turn → Bool
  | [] => decide (distance x y = 1 ∧ r = 0)
  | m :: ms => decide (0 < after x y m) &&
      checkFinish (x - dx m) (y - dy m) (updateSpin m r) ms

theorem checkFinish_sound {s : Board} {r : Spin} {ms : List Turn}
    (hr : Matches s r) (h : checkFinish s.x s.y r ms = true) : Completes s ms := by
  induction ms generalizing s r with
  | nil =>
    rw [checkFinish, decide_eq_true_eq] at h
    exact (win_iff hr).mpr h
  | cons m ms ih =>
    rw [checkFinish, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, ih ((matches_roll s r m).mpr hr) h.2⟩

/-- The four rows of lists correspond to the four possible adjacent cells. -/
private def finish0 (r : Spin) : List Turn :=
  match r.val with
  | 0 => []
  | 1 => [3, 3, 0, 2]
  | 2 => [2, 2, 0, 3]
  | 3 => [1, 2, 0, 3]
  | 4 => [2, 0]
  | 5 => [3, 0, 0, 2]
  | 6 => [3, 3, 1, 2, 2, 0]
  | 7 => [3, 1, 1, 2, 0, 0]
  | 8 => [3, 0]
  | 9 => [1, 3, 0, 2]
  | 10 => [2, 1, 3, 0]
  | 11 => [3, 1, 2, 0]
  | _ => []

private def finish1 (r : Spin) : List Turn :=
  match r.val with
  | 0 => []
  | 1 => [3, 0, 2, 1]
  | 2 => [2, 0, 3, 1]
  | 3 => [3, 1]
  | 4 => [0, 3, 1, 2]
  | 5 => [3, 1, 1, 2]
  | 6 => [3, 3, 1, 1, 2, 2]
  | 7 => [3, 0, 0, 2, 1, 1]
  | 8 => [0, 2, 1, 3]
  | 9 => [2, 1]
  | 10 => [2, 2, 1, 3]
  | 11 => [3, 3, 1, 2]
  | _ => []

private def finish2 (r : Spin) : List Turn :=
  match r.val with
  | 0 => []
  | 1 => [3, 0, 2, 1]
  | 2 => [1, 2]
  | 3 => [1, 1, 2, 0]
  | 4 => [3, 1, 2, 2]
  | 5 => [1, 2, 2, 0]
  | 6 => [1, 3, 0, 2, 1, 2]
  | 7 => [1, 2, 1, 3, 0, 2]
  | 8 => [0, 0, 2, 1]
  | 9 => [3, 0, 2, 2]
  | 10 => [0, 2]
  | 11 => [3, 1, 2, 0]
  | _ => []

private def finish3 (r : Spin) : List Turn :=
  match r.val with
  | 0 => []
  | 1 => [1, 3]
  | 2 => [2, 0, 3, 1]
  | 3 => [2, 0, 3, 3]
  | 4 => [0, 0, 3, 1]
  | 5 => [1, 3, 3, 0]
  | 6 => [1, 3, 1, 3, 0, 2]
  | 7 => [1, 3, 1, 2, 0, 3]
  | 8 => [2, 1, 3, 3]
  | 9 => [1, 1, 3, 0]
  | 10 => [2, 1, 3, 0]
  | 11 => [0, 3]
  | _ => []


def finish (x y : ℤ) (r : Spin) : List Turn :=
  if x = 1 then finish0 r else if x = -1 then finish1 r
  else if y = 1 then finish2 r else finish3 r

theorem finish_adjacent (x y : ℤ) (h : distance x y = 1) :
    ∀ r : Spin, compatible x y r →
      Stay (finish x y r) ∧ (finish x y r).length ≤ 6 ∧
      checkFinish x y r (finish x y r) = true := by
  have hx : x = 0 ∧ (y = 1 ∨ y = -1) ∨ y = 0 ∧ (x = 1 ∨ x = -1) := by
    simp only [distance, abs_eq_max_neg] at h
    omega
  rcases hx with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> decide +kernel

def approach (x y : ℤ) : Turn :=
  if 0 < x then 0 else if x < 0 then 1 else if 0 < y then 2 else 3

theorem approach_spec (x y : ℤ) (h : 1 < distance x y) :
    (approach x y).val < 4 ∧
      distance (x - dx (approach x y)) (y - dy (approach x y)) = distance x y - 1 := by
  simp only [distance, abs_eq_max_neg] at h
  unfold approach
  split_ifs <;> norm_num [distance, dx, dy, abs_eq_max_neg] <;> omega

theorem first_only {s : Board} {r : Spin} (hc : s.clear) (hr : Matches s r)
    (hp : compatible s.x s.y r) (n : ℕ) (he : distance s.x s.y = (n : ℤ) + 1) :
    ∃ ms, Completes s ms ∧ Stay ms ∧ ms.length ≤ n + 6 := by
  induction n generalizing s r with
  | zero =>
    have hd : distance s.x s.y = 1 := by omega
    obtain ⟨hst, hl, hh⟩ := finish_adjacent _ _ hd r hp
    exact ⟨_, checkFinish_sound hr hh, hst, hl⟩
  | succ n ih =>
    let m := approach s.x s.y
    obtain ⟨hm, ha⟩ := approach_spec s.x s.y (by omega)
    have hdist : distance (s.roll m).x (s.roll m).y = (n : ℤ) + 1 := by
      change distance (s.x - dx (approach _ _)) (s.y - dy (approach _ _)) = _
      rw [ha]
      omega
    have hclear : (s.roll m).clear := by
      unfold Board.clear
      omega
    obtain ⟨ms, hw, hs, hl⟩ := ih hclear ((matches_roll s r m).mpr hr)
      ((compatible_roll _ _ _ _).mpr hp) hdist
    refine ⟨m :: ms, ⟨hclear, hw⟩, ?_, ?_⟩
    · intro a ha'
      rcases List.mem_cons.mp ha' with rfl | h
      · exact hm
      · exact hs a h
    · rw [List.length_cons]
      omega

theorem one_die_iff (s : Board) (hc : s.clear) :
    (∃ ms, Completes s ms ∧ Stay ms ∧ (ms.length : ℤ) ≤ distance s.x s.y + 5) ↔
      Eligible s := by
  constructor
  · rintro ⟨ms, hm, _, _⟩
    exact eligible_of_play (play_of_list hm)
  · rintro ⟨r, hr, hp⟩
    have hd : 0 < distance s.x s.y := hc
    obtain ⟨ms, hm, hs, hl⟩ := first_only hc hr hp
      (distance s.x s.y - 1).toNat (by omega)
    exact ⟨ms, hm, hs, by omega⟩

end Dice
