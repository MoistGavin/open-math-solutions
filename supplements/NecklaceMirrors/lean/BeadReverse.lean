import BeadRuns

/-! # Reversing an actual bead word

Strip the first one-run from a word cut at its start. The remainder begins
and ends with a zero-run. Reversing it reverses both the full list of
zero-run lengths and the tail of the list of one-run lengths.
-/

namespace Bead

private def inside : List ℕ → List ℕ → Word
  | [], _ => []
  | z :: _, [] => List.replicate z false
  | z :: zs, x :: xs =>
    List.replicate z false ++ (List.replicate x true ++ inside zs xs)

private theorem inside_append (zs xs : List ℕ) (h : zs.length = xs.length + 1) (z x : ℕ) :
    inside (zs ++ [z]) (xs ++ [x]) =
      inside zs xs ++ (List.replicate x true ++ List.replicate z false) := by
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
        List.length_eq_zero_iff] at h
      subst vs
      rfl
  | cons u us ih =>
    cases zs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.cons_append, inside, ih vs h, List.append_assoc]

private theorem inside_reverse (zs xs : List ℕ) (h : zs.length = xs.length + 1) :
    (inside zs xs).reverse = inside zs.reverse xs.reverse := by
  induction xs generalizing zs with
  | nil =>
    cases zs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, List.length_nil, Nat.succ.injEq,
        List.length_eq_zero_iff] at h
      subst vs
      simp [inside]
  | cons u us ih =>
    cases zs with
    | nil => simp at h
    | cons v vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      have h' : vs.reverse.length = us.reverse.length + 1 := by simpa using h
      simp only [List.reverse_cons, inside_append _ _ h', inside, List.reverse_append,
        List.reverse_replicate, ih vs h, List.append_assoc]

private theorem split_bits (p : Block) (l : List Block) :
    bits (p :: l) = List.replicate p.ones true ++
      inside (p.zeros :: l.map Block.zeros) (l.map Block.ones) := by
  induction l generalizing p with
  | nil => simp [bits_cons, inside]
  | cons q l ih =>
    rw [bits_cons, ih q]
    rfl

variable {r a b : ℕ} [NeZero r]

private theorem blocks_start (p : Run.Runs r a b) :
    blocks p = atSlot p 0 :: (blocks p).tail := by
  have h : blocks p ≠ [] := by
    intro hh
    have he := blocks_length p
    rw [hh, List.length_nil] at he
    exact NeZero.ne r he.symm
  have he := List.cons_head_tail h
  rw [List.head_eq_getElem, blocks_getElem, Nat.cast_zero] at he
  exact he.symm

private theorem split_blocks (p : Run.Runs r a b) :
    bits (blocks p) = List.replicate (p.1.len 0) true ++
      inside ((blocks p).map Block.zeros) ((blocks p).map Block.ones).tail := by
  rw [blocks_start p, split_bits]
  rfl

private theorem reverse_zeros (p : Run.Runs r a b) :
    (blocks (Run.reverseRuns p)).map Block.zeros = ((blocks p).map Block.zeros).reverse := by
  apply List.ext_getElem (by simp only [List.length_reverse, List.length_map, blocks_length])
  intro i hi hj
  simp only [List.length_map, blocks_length] at hi
  rw [List.getElem_map, List.getElem_reverse, List.getElem_map,
    blocks_getElem, blocks_getElem, List.length_map, blocks_length]
  change p.2.len (-1-(i:ZMod r)) = p.2.len (↑(r - 1 - i))
  rw [Nat.cast_sub (by omega : i ≤ r-1), Nat.cast_sub (by omega : 1 ≤ r),
    ZMod.natCast_self, Nat.cast_one, zero_sub]

private theorem reverse_ones (p : Run.Runs r a b) :
    ((blocks (Run.reverseRuns p)).map Block.ones).tail =
      ((blocks p).map Block.ones).tail.reverse := by
  apply List.ext_getElem (by simp only [List.length_reverse, List.length_tail, List.length_map,
    blocks_length])
  intro i hi hj
  simp only [List.length_tail, List.length_map, blocks_length] at hi
  rw [List.getElem_tail, List.getElem_map, List.getElem_reverse, List.getElem_tail,
    List.getElem_map, blocks_getElem, blocks_getElem, List.length_tail, List.length_map,
    blocks_length]
  change p.1.len (0-↑(i+1)) = p.1.len (↑(r - 1 - 1 - i + 1))
  rw [show r-1-1-i+1 = r-(i+1) by omega, Nat.cast_sub (by omega : i+1 ≤ r),
    ZMod.natCast_self]

/-- Reversing a bead list sends its first one-run to the final position.
Rotate to that position to keep the distinguished one-run. -/
theorem reverse_bits (p : Run.Runs r a b) :
    (bits (blocks p)).reverse.rotate ((bits (blocks p)).length - p.1.len 0) =
      bits (blocks (Run.reverseRuns p)) := by
  have hr := NeZero.pos r
  have h : ((blocks p).map Block.zeros).length =
      ((blocks p).map Block.ones).tail.length + 1 := by
    simp only [List.length_map, List.length_tail, blocks_length]
    omega
  rw [split_blocks p, split_blocks (Run.reverseRuns p), reverse_zeros, reverse_ones,
    ← inside_reverse _ _ h, List.reverse_append, List.reverse_replicate,
    List.length_append, List.length_replicate, Nat.add_sub_cancel_left]
  rw [← List.length_reverse (as := inside _ _), List.rotate_append_length_eq]
  change _ = List.replicate (p.1.len (0-0)) true ++ _
  rw [sub_zero]

/-- Moving past the first block rotates the rows by one. -/
theorem rotate_first_block (p : Run.Runs r a b) :
    (bits (blocks p)).rotate (p.1.len 0 + p.2.len 0) = bits (blocks (Run.rotate p 1)) := by
  rw [blocks_rotate, ZMod.val_one_eq_one_mod]
  have he : (blocks p).rotate (1%r) = (blocks p).rotate 1 := by
    simpa only [blocks_length] using List.rotate_mod (blocks p) 1
  rw [he, blocks_start p, List.rotate_cons_succ, List.rotate_zero, bits_append]
  let q := atSlot p 0
  have hq : q.word.length = p.1.len 0 + p.2.len 0 := by
    rw [Block.word, List.length_append, List.length_replicate, List.length_replicate]
    rfl
  have hs : bits [q] = q.word := by simp [bits]
  rw [← hq, hs]
  exact List.rotate_append_length_eq q.word (bits (blocks p).tail)

/-- Equivalently, move past the initial zero-run of the reversed bead list.
Its length is that of the last original zero-run. -/
theorem reverse_bits_last (p : Run.Runs r a b) :
    (bits (blocks p)).reverse.rotate (p.2.len (-1)) =
      bits (blocks (Run.rotate (Run.reverseRuns p) 1)) := by
  have h := rotate_first_block (Run.reverseRuns p)
  change (bits (blocks (Run.reverseRuns p))).rotate
    (p.1.len (0-0) + p.2.len (-1-0)) = _ at h
  rw [sub_zero, sub_zero, ← reverse_bits, List.rotate_rotate] at h
  have he : p.1.len 0 ≤ (bits (blocks p)).length := by
    rw [length_word, ones_bits, zeros_bits, blocks_ones, blocks_zeros]
    exact (p.1.len_le 0).trans (Nat.le_add_right _ _)
  rw [← Nat.add_assoc, Nat.sub_add_cancel he, ← List.rotate_rotate] at h
  have hr := List.rotate_length (bits (blocks p)).reverse
  rw [List.length_reverse] at hr
  rw [hr] at h
  exact h

end Bead
