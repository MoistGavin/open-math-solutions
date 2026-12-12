import BeadDecode

/-! A rotation between two normalized words must cut at a block boundary.
The same statement preserves proper cuts, so it also detects primitivity. -/

namespace Bead

/-- Only rotation by zero modulo the length fixes the list. -/
def Primitive {α : Type} (l : List α) : Prop :=
  ∀ k, k < l.length → l.rotate k = l → k = 0

theorem Primitive.rotate {α : Type} {l : List α} (h : Primitive l) (k : ℕ) :
    Primitive (l.rotate k) := by
  intro j hj he
  rw [List.length_rotate] at hj
  rw [List.rotate_rotate, Nat.add_comm, ← List.rotate_rotate, List.rotate_eq_rotate] at he
  exact h j hj he

theorem primitive_congr {α : Type} {l m : List α} (h : l ~r m) :
    Primitive l ↔ Primitive m := by
  constructor
  · intro hp
    obtain ⟨k,rfl⟩ := h
    exact hp.rotate k
  · intro hp
    obtain ⟨k,rfl⟩ := h.symm
    exact hp.rotate k

theorem rotated_iff_split {α : Type} (l m : List α) :
    l ~r m ↔ ∃ u v, l = u ++ v ∧ m = v ++ u := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨l.take (k%l.length),l.drop (k%l.length),
      (List.take_append_drop _ _).symm,List.rotate_eq_drop_append_take_mod⟩
  · rintro ⟨u,v,rfl,rfl⟩
    exact List.isRotated_append

theorem proper_cut {α : Type} (l : List α) :
    ¬Primitive l ↔ ∃ u v, u ≠ [] ∧ v ≠ [] ∧ l = u ++ v ∧ l = v ++ u := by
  constructor
  · intro h
    unfold Primitive at h
    push Not at h
    obtain ⟨k,hk,he,hne⟩ := h
    have hl : l ≠ [] := List.length_pos_iff_ne_nil.mp (by omega)
    refine ⟨l.take k, l.drop k, ?_, ?_, (List.take_append_drop _ _).symm, ?_⟩
    · exact mt List.take_eq_nil_iff.mp (fun h => h.elim hne hl)
    · exact mt List.drop_eq_nil_iff.mp (Nat.not_le.mpr hk)
    · rw [List.rotate_eq_drop_append_take hk.le] at he
      exact he.symm
  · rintro ⟨u,v,hu,hv,rfl,he⟩ hp
    have hu' := List.length_pos_of_ne_nil hu
    have hv' := List.length_pos_of_ne_nil hv
    have hk : u.length < (u ++ v).length := by rw [List.length_append]; omega
    exact hu'.ne' (hp _ hk ((List.rotate_append_length_eq u v).trans he.symm))

theorem split_normal {u v : Word} (hu : u ≠ [])
    (huv : Normal (u ++ v)) (hvu : Normal (v ++ u)) : Normal u := by
  refine ⟨?_,?_⟩
  · rw [← List.head?_append_of_ne_nil (l₂ := v) u hu]
    exact huv.1
  · rw [← List.getLast?_append_of_ne_nil v hu]
    exact hvu.2

theorem split_bits {l m : List Block} {u v : Word} (hu : u ≠ []) (hv : v ≠ [])
    (hl : bits l = u ++ v) (hm : bits m = v ++ u) :
    ∃ x y : List Block, x ≠ [] ∧ y ≠ [] ∧ l = x ++ y ∧ m = y ++ x := by
  have hn : Normal (u ++ v) := by
    rw [← hl]
    exact normal_bits (fun h => by simp [h,hu] at hl)
  have hn' : Normal (v ++ u) := by
    rw [← hm]
    exact normal_bits (fun h => by simp [h,hv] at hm)
  obtain ⟨x,rfl⟩ := decode (split_normal hu hn hn')
  obtain ⟨y,rfl⟩ := decode (split_normal hv hn' hn)
  rw [← bits_append] at hl hm
  exact ⟨x,y,mt bits_eq_nil.mpr hu,mt bits_eq_nil.mpr hv,
    bits_injective hl,bits_injective hm⟩

theorem bits_rotated {l m : List Block} : bits l ~r bits m ↔ l ~r m := by
  rw [rotated_iff_split, rotated_iff_split]
  constructor
  · rintro ⟨u,v,hl,hm⟩
    by_cases hu : u = []
    · simp only [hu,List.nil_append,List.append_nil] at hl hm
      exact ⟨l,[],by simp,by simpa using bits_injective (hm.trans hl.symm)⟩
    by_cases hv : v = []
    · simp only [hv,List.nil_append,List.append_nil] at hl hm
      exact ⟨l,[],by simp,by simpa using bits_injective (hm.trans hl.symm)⟩
    obtain ⟨x,y,_,_,hx,hy⟩ := split_bits hu hv hl hm
    exact ⟨x,y,hx,hy⟩
  · rintro ⟨u,v,rfl,rfl⟩
    exact ⟨bits u,bits v,bits_append _ _,bits_append _ _⟩

theorem primitive_bits (l : List Block) : Primitive (bits l) ↔ Primitive l := by
  rw [← not_iff_not, proper_cut, proper_cut]
  constructor
  · rintro ⟨u,v,hu,hv,hl,hm⟩
    exact split_bits hu hv hl hm
  · rintro ⟨x,y,hx,hy,hl,hm⟩
    exact ⟨bits x,bits y,mt bits_eq_nil.mp hx,mt bits_eq_nil.mp hy,
      by rw [hl,bits_append],by rw [hm,bits_append]⟩

end Bead
