import BeadBits
import RunPairs
import Mathlib.Algebra.BigOperators.Fin

/-! # From cyclic rows to lists of blocks

Reading the two positive rows in index order gives a list of positive
one-run and zero-run pairs. Changing the initial one-run rotates this list.
-/

namespace Bead

variable {r a b : ℕ} [NeZero r]

def slots (r : ℕ) [NeZero r] : Fin r ≃ ZMod r where
  toFun i := (i.val : ZMod r)
  invFun i := ⟨i.val, i.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv i := ZMod.natCast_zmod_val i

def atSlot (p : Run.Runs r a b) (i : ZMod r) : Block :=
  ⟨p.1.len i, p.2.len i, p.1.positive i, p.2.positive i⟩

def blocks (p : Run.Runs r a b) : List Block :=
  List.ofFn (fun i : Fin r => atSlot p (slots r i))

theorem blocks_length (p : Run.Runs r a b) : (blocks p).length = r :=
  List.length_ofFn

theorem blocks_getElem (p : Run.Runs r a b) (i : ℕ) (hi : i < (blocks p).length) :
    (blocks p)[i] = atSlot p i := by
  exact List.getElem_ofFn (f := fun i : Fin r => atSlot p (slots r i)) hi

theorem blocks_ones (p : Run.Runs r a b) : ((blocks p).map Block.ones).sum = a := by
  rw [blocks, List.map_ofFn, List.sum_ofFn]
  exact ((slots r).sum_comp p.1.len).trans p.1.total

theorem blocks_zeros (p : Run.Runs r a b) : ((blocks p).map Block.zeros).sum = b := by
  rw [blocks, List.map_ofFn, List.sum_ofFn]
  exact ((slots r).sum_comp p.2.len).trans p.2.total

theorem blocks_injective : Function.Injective (@blocks r a b _) := by
  intro p q h
  apply Run.runs_ext
  intro i
  obtain ⟨j,rfl⟩ := (slots r).surjective i
  have he := congrFun (List.ofFn_injective h) j
  exact ⟨congrArg Block.ones he, congrArg Block.zeros he⟩

theorem blocks_surj (l : List Block) (hl : l.length = r) (ha : (l.map Block.ones).sum = a)
    (hb : (l.map Block.zeros).sum = b) : ∃ p : Run.Runs r a b, blocks p = l := by
  subst r
  let f (i : ZMod l.length) := l.get ((slots l.length).symm i)
  have he : List.ofFn (fun i => f (slots l.length i)) = l := by
    simp only [f, Equiv.symm_apply_apply, List.ofFn_get]
  have ht (g : Block → ℕ) : ∑ i, g (f i) = (l.map g).sum := by
    have h := congrArg (fun v : List Block => (v.map g).sum) he
    simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at h
    exact ((slots l.length).sum_comp (fun i => g (f i))).symm.trans h
  let x : Run.Row (ZMod l.length) a :=
    ⟨fun i => (f i).ones, fun i => (f i).pos₁, (ht Block.ones).trans ha⟩
  let y : Run.Row (ZMod l.length) b :=
    ⟨fun i => (f i).zeros, fun i => (f i).pos₀, (ht Block.zeros).trans hb⟩
  exact ⟨(x,y), he⟩

theorem blocks_rotate (p : Run.Runs r a b) (t : ZMod r) :
    blocks (Run.rotate p t) = (blocks p).rotate t.val := by
  apply List.ext_getElem (by simp only [List.length_rotate, blocks_length])
  intro i hi hj
  rw [blocks_getElem, List.getElem_rotate, blocks_getElem, blocks_length]
  change atSlot p ((i : ZMod r)+t) = _
  conv_rhs => rw [← ZMod.val_natCast_of_lt (a := i) (n := r) (by rw [blocks_length] at hi; exact hi)]
  rw [← ZMod.val_add, ZMod.natCast_zmod_val]

end Bead
