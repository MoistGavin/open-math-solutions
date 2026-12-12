import BeadRotation
import BeadRuns

/-! # Primitive necklaces as quotients of Boolean lists

The run-to-word encoding preserves rotations in both directions. Proper
cuts on the list of blocks coincide with proper cuts between normalized
bead words. This gives an equivalence on primitive rotation classes.
-/

namespace Bead

variable {r a b : ℕ} [NeZero r]

def encode (p : Run.Runs r a b) : Word := bits (blocks p)

theorem encode_counts (p : Run.Runs r a b) :
    (encode p).count true = a ∧ (encode p).count false = b ∧
    (encode p).length = a+b ∧ changes (encode p) = 2*r := by
  unfold encode
  rw [length_word, ones_bits, zeros_bits, changes_bits, blocks_length, blocks_ones, blocks_zeros]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem encode_normal (p : Run.Runs r a b) : Normal (encode p) :=
  normal_bits (List.length_pos_iff_ne_nil.mp ((blocks_length p).symm ▸ NeZero.pos r))

theorem encode_rotate (p : Run.Runs r a b) (t : ZMod r) : encode p ~r encode (Run.rotate p t) :=
  bits_rotated.mpr ⟨t.val,(blocks_rotate p t).symm⟩

theorem encode_rotated_iff (p q : Run.Runs r a b) :
    encode p ~r encode q ↔ ∃ t, Run.rotate p t = q := by
  rw [encode, encode, bits_rotated]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨(k : ZMod r),blocks_injective ?_⟩
    rw [blocks_rotate, ZMod.val_natCast]
    have he := List.rotate_mod (blocks p) k
    rw [blocks_length] at he
    exact he.trans h
  · rintro ⟨t,rfl⟩
    exact ⟨t.val,(blocks_rotate p t).symm⟩

theorem primitive_iff (p : Run.Runs r a b) :
    Primitive (encode p) ↔ Run.Primitive p := by
  rw [encode, primitive_bits]
  constructor
  · intro h t ht
    have he : (blocks p).rotate t.val = blocks p := by
      rw [← blocks_rotate, Run.stable_iff.mp ht]
    have hz := h t.val (by rw [blocks_length]; exact t.val_lt) he
    exact ZMod.val_injective r (by simpa using hz)
  · intro h k hk he
    rw [blocks_length] at hk
    have hz : (k : ZMod r) = 0 := by
      apply h
      apply Run.stable_iff.mpr
      apply blocks_injective
      rw [blocks_rotate, ZMod.val_natCast_of_lt hk, he]
    simpa [ZMod.val_natCast_of_lt hk] using congrArg ZMod.val hz

/-- A mixed Boolean word with given color totals and a given number of
transitions, counted cyclically, and no nontrivial rotational stabilizer. -/
structure Valid (a b r : ℕ) (w : Word) : Prop where
  ones : w.count true = a
  zeros : w.count false = b
  changes_eq : changes w = 2*r
  primitive : Primitive w

omit [NeZero r] in
theorem Valid.rotate {u v : Word} (h : Valid a b r u) (rot : u ~r v) : Valid a b r v := by
  obtain ⟨k,rfl⟩ := rot
  exact ⟨((List.rotate_perm _ _).count_eq _).trans h.ones,
    ((List.rotate_perm _ _).count_eq _).trans h.zeros,
    (changes_rotate _ _).trans h.changes_eq, h.primitive.rotate k⟩

theorem valid_encode (p : Run.Runs r a b) : Valid a b r (encode p) ↔ Run.Primitive p := by
  obtain ⟨h1,h0,_,hc⟩ := encode_counts p
  exact ⟨fun h => (primitive_iff p).mp h.primitive,
    fun h => ⟨h1,h0,hc,(primitive_iff p).mpr h⟩⟩

theorem represent {w : Word} (hw : Valid a b r w) (ha : 0 < a) (hb : 0 < b) :
    ∃ p : Run.Runs r a b, w ~r encode p := by
  have h1 := List.count_pos_iff.mp (show 0 < w.count true by rw [hw.ones]; exact ha)
  have h0 := List.count_pos_iff.mp (show 0 < w.count false by rw [hw.zeros]; exact hb)
  obtain ⟨u,hrot,hn⟩ := normalize h1 h0
  obtain ⟨l,rfl⟩ := decode hn
  obtain ⟨he,hf,hc,_⟩ := hw.rotate hrot
  rw [ones_bits] at he
  rw [zeros_bits] at hf
  rw [changes_bits] at hc
  obtain ⟨p,hp⟩ := blocks_surj l (Nat.mul_left_cancel (by decide : 0 < 2) hc) he hf
  exact ⟨p,by rw [encode,hp]; exact hrot⟩

def wordSetoid (P : Word → Prop) : Setoid {w : Word // P w} where
  r u v := u.val ~r v.val
  iseqv := ⟨fun _ => List.IsRotated.refl _,fun h => h.symm,fun h h' => h.trans h'⟩

abbrev Classes (P : Word → Prop) := Quotient (wordSetoid P)
abbrev Necklace (a b r : ℕ) := Classes (Valid a b r)

/-- A change of representatives for any rotation-invariant family of primitive words. -/
noncomputable def classesEquiv (ha : 0 < a) (hb : 0 < b) (C : Run.Runs r a b → Prop)
    (P : Word → Prop) (hP : ∀ w, P w → Valid a b r w)
    (hrot : ∀ w v, w ~r v → P w → P v)
    (henc : ∀ p, C p ↔ P (encode p)) : Run.Classes C ≃ Classes P := by
  let f : Run.Classes C → Classes P := Quotient.map
    (fun p => ⟨encode p.val,(henc p.val).mp p.property⟩)
    (fun p q he => (encode_rotated_iff p.val q.val).mpr he)
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro u v
    refine Quotient.inductionOn₂ u v ?_
    intro p q h
    exact Quotient.sound ((encode_rotated_iff _ _).mp (Quotient.exact h))
  · intro w
    refine Quotient.inductionOn w ?_
    intro u
    obtain ⟨p,he⟩ := represent (hP _ u.property) ha hb
    have hp := (henc p).mpr (hrot _ _ he u.property)
    exact ⟨Quotient.mk (Run.rotationSetoid C) ⟨p,hp⟩,Quotient.sound he.symm⟩

noncomputable def necklaceEquiv (ha : 0 < a) (hb : 0 < b) :
    Run.Necklace r a b ≃ Necklace a b r :=
  classesEquiv ha hb Run.Primitive (Valid a b r) (fun _ h => h)
    (fun _ _ h hw => hw.rotate h) (fun p => (valid_encode p).symm)

theorem card_necklace (ha : 0 < a) (hb : 0 < b) :
    Nat.card (Necklace a b r) = Run.M a b r := by
  rw [← Nat.card_congr (necklaceEquiv (r := r) ha hb), Run.M, dif_neg (NeZero.ne r)]

end Bead
