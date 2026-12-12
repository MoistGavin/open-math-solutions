import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Cyclically indexed positive run lengths

A tuple lists lengths of the one-runs and the following zero-runs. Translation
acts on both coordinates identically. A reflection acts with offsets s and
s-1 respectively, since zero-run i occurs between one-runs i and i+1.
-/

namespace Run

/-- Positive entries of prescribed total. -/
structure Row (I : Type) [Fintype I] (a : ℕ) where
  len : I → ℕ
  positive : ∀ i, 0 < len i
  total : ∑ i, len i = a

namespace Row

variable {I J : Type} [Fintype I] [Fintype J] {a : ℕ}

theorem ext {x y : Row I a} (h : ∀ i, x.len i = y.len i) : x = y := by
  cases x
  cases y
  congr
  exact funext h

theorem len_le (x : Row I a) (i : I) : x.len i ≤ a := by
  apply le_trans _ x.total.le
  exact Finset.single_le_sum (f := x.len) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

instance : Finite (Row I a) := by
  let f : Row I a → (I → Fin (a+1)) := fun x i => ⟨x.len i, Nat.lt_succ_of_le (x.len_le i)⟩
  exact Finite.of_injective f fun _ _ h => ext fun i => congrArg Fin.val (congrFun h i)

/-- Pull a row back along a bijection of its index sets. -/
def reindex (x : Row I a) (e : J ≃ I) : Row J a where
  len j := x.len (e j)
  positive j := x.positive (e j)
  total := (e.sum_comp x.len).trans x.total

def relabel (e : J ≃ I) : Row I a ≃ Row J a where
  toFun x := reindex x e
  invFun y := reindex y e.symm
  left_inv x := ext fun i => congrArg x.len (e.apply_symm_apply i)
  right_inv y := ext fun j => congrArg y.len (e.symm_apply_apply j)

end Row

/-- Indexed binary runs with r copies of each color and totals a,b. -/
abbrev Runs (r a b : ℕ) [NeZero r] :=
  Row (ZMod r) a × Row (ZMod r) b

variable {r a b : ℕ} [NeZero r]

theorem runs_ext {p q : Runs r a b}
    (h : ∀ i, p.1.len i = q.1.len i ∧ p.2.len i = q.2.len i) : p = q :=
  Prod.ext (Row.ext fun i => (h i).1) (Row.ext fun i => (h i).2)

/-- Move the start to one-run t. -/
def rotate (p : Runs r a b) (t : ZMod r) : Runs r a b :=
  (p.1.reindex (Equiv.addRight t), p.2.reindex (Equiv.addRight t))

def Stable (p : Runs r a b) (t : ZMod r) : Prop :=
  ∀ i, p.1.len (i+t) = p.1.len i ∧ p.2.len (i+t) = p.2.len i

def Reflect (p : Runs r a b) (s : ZMod r) : Prop :=
  ∀ i, p.1.len (s-i) = p.1.len i ∧ p.2.len (s-1-i) = p.2.len i

def Primitive (p : Runs r a b) : Prop := ∀ t, Stable p t → t = 0

def SelfMirror (p : Runs r a b) : Prop := ∃ s, Reflect p s

abbrev Axis (p : Runs r a b) := {s : ZMod r // Reflect p s}

abbrev Marked (r a b : ℕ) [NeZero r] :=
  {w : Runs r a b × ZMod r // Reflect w.1 w.2}

theorem rotate_eq_iff {p q : Runs r a b} {t : ZMod r} :
    rotate p t = q ↔ ∀ i, p.1.len (i+t) = q.1.len i ∧ p.2.len (i+t) = q.2.len i := by
  constructor
  · rintro rfl i
    exact ⟨rfl,rfl⟩
  · exact runs_ext (p := rotate p t) (q := q)

theorem rotate_zero (p : Runs r a b) : rotate p 0 = p := by
  apply rotate_eq_iff.mpr
  intro i
  rw [add_zero]
  exact ⟨rfl,rfl⟩

theorem rotate_add (p : Runs r a b) (s t : ZMod r) :
    rotate (rotate p s) t = rotate p (s+t) := by
  apply runs_ext
  intro i
  change p.1.len (i+t+s) = p.1.len (i+(s+t)) ∧ p.2.len (i+t+s) = p.2.len (i+(s+t))
  rw [show i+t+s = i+(s+t) by abel]
  exact ⟨rfl,rfl⟩

theorem stable_iff {p : Runs r a b} {t : ZMod r} : Stable p t ↔ rotate p t = p :=
  rotate_eq_iff.symm

theorem stable_zero (p : Runs r a b) : Stable p 0 := stable_iff.mpr (rotate_zero p)

theorem stable_add {p : Runs r a b} {s t : ZMod r} (hs : Stable p s) (ht : Stable p t) :
    Stable p (s+t) := by
  rw [stable_iff, ← rotate_add, stable_iff.mp hs, stable_iff.mp ht]

theorem stable_neg {p : Runs r a b} {s : ZMod r} (hs : Stable p s) : Stable p (-s) := by
  have h := rotate_add p s (-s)
  rw [add_neg_cancel, rotate_zero, stable_iff.mp hs] at h
  exact stable_iff.mpr h

theorem stable_sub {p : Runs r a b} {s t : ZMod r} (hs : Stable p s) (ht : Stable p t) :
    Stable p (s-t) := by
  rw [sub_eq_add_neg]
  exact stable_add hs (stable_neg ht)

theorem stable_rotate {p : Runs r a b} {s : ZMod r} (hs : Stable p s) (t : ZMod r) :
    Stable (rotate p t) s := by
  rw [stable_iff, rotate_add, add_comm t s, ← rotate_add, stable_iff.mp hs]

theorem primitive_rotate {p : Runs r a b} (hp : Primitive p) (t : ZMod r) :
    Primitive (rotate p t) := by
  intro s hs
  have h := stable_rotate hs (-t)
  rw [rotate_add, add_neg_cancel, rotate_zero] at h
  exact hp _ h

theorem rotate_injective {p : Runs r a b} (hp : Primitive p) :
    Function.Injective (rotate p) := by
  intro s t he
  apply sub_eq_zero.mp
  apply hp
  rw [stable_iff, sub_eq_add_neg, ← rotate_add, he, rotate_add, add_neg_cancel, rotate_zero]

/-- Composing two reflections gives translation by the parameter difference.
The extra -1 in the second coordinate cancels. -/
theorem reflections_compose {p : Runs r a b} {s t : ZMod r}
    (hs : Reflect p s) (ht : Reflect p t) : Stable p (t-s) := by
  intro i
  constructor
  · rw [show i+(t-s) = t-(s-i) by abel, (ht _).1, (hs _).1]
  · rw [show i+(t-s) = t-1-(s-1-i) by abel, (ht _).2, (hs _).2]

theorem reflection_unique {p : Runs r a b} (hp : Primitive p) {s t : ZMod r}
    (hs : Reflect p s) (ht : Reflect p t) : s = t :=
  sub_eq_zero.mp (hp _ (reflections_compose ht hs))

theorem reflect_rotate {p : Runs r a b} {s : ZMod r} (hs : Reflect p s) (t : ZMod r) :
    Reflect (rotate p t) (s-t-t) := by
  intro i
  change p.1.len (s-t-t-i+t) = p.1.len (i+t) ∧ p.2.len (s-t-t-1-i+t) = p.2.len (i+t)
  rw [show s-t-t-i+t = s-(i+t) by abel, show s-t-t-1-i+t = s-1-(i+t) by abel]
  exact hs _

theorem selfMirror_rotate {p : Runs r a b} (hp : SelfMirror p) (t : ZMod r) :
    SelfMirror (rotate p t) := by
  obtain ⟨s, hs⟩ := hp
  exact ⟨_, reflect_rotate hs t⟩

theorem card_axis_primitive {p : Runs r a b} (hp : Primitive p) (hm : SelfMirror p) :
    Nat.card (Axis p) = 1 := by
  obtain ⟨s, hs⟩ := hm
  exact Nat.card_eq_one_iff_unique.mpr
    ⟨⟨fun x y => Subtype.ext (reflection_unique hp x.property y.property)⟩, ⟨⟨s,hs⟩⟩⟩

end Run
