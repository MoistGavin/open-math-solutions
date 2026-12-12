import InvolutionSets

/-!
Read an upper-set word alternately from the left and from the right,
complementing the bits read from the right. The marked positions in the
new word are down steps. The result is a nonnegative ballot prefix exactly
when the original set satisfies the admissibility inequalities.
-/
namespace IncCycles
open Finset
namespace Ballot
variable {n : ℕ}

def pref (w : Finset ℕ) (k : ℕ) := w.filter (· < k)
def Good (w : Finset ℕ) : Prop := ∀ k, 2 * (pref w k).card ≤ k

@[simp] theorem mem_pref {w : Finset ℕ} {i k : ℕ} :
    i ∈ pref w k ↔ i ∈ w ∧ i < k := mem_filter

theorem pref_of_bound {w : Finset ℕ} {k : ℕ} (hw : w ⊆ range k) : pref w k = w :=
  filter_true_of_mem fun _ hi => mem_range.mp (hw hi)

theorem pref_succ_le (w : Finset ℕ) (k : ℕ) :
    (pref w (k+1)).card ≤ (pref w k).card + 1 := by
  apply le_trans _ (card_insert_le k (pref w k))
  apply card_le_card
  intro i hi
  rw [mem_pref] at hi
  rw [mem_insert,mem_pref]
  by_cases he : i = k
  · exact .inl he
  · exact .inr ⟨hi.1,by omega⟩

private theorem odd_test {w : Finset ℕ} (hw : w ⊆ range n) :
    Good w ↔ ∀ k, 2*k+1 ≤ n → (pref w (2*k+1)).card ≤ k := by
  constructor
  · intro h k _
    have := h (2*k+1)
    omega
  · intro h
    have aux (m : ℕ) (hm : m ≤ n) : 2 * (pref w m).card ≤ m := by
      by_cases e : m = 0
      · simp [e,pref]
      let k := (m-1)/2
      have ht := h k (by unfold k; omega)
      have hb := pref_succ_le w (2*k+1)
      rcases (show m=2*k+1 ∨ m=2*k+1+1 by unfold k; omega) with he|he <;>
        rw [he] <;> omega
    intro m
    by_cases hm : m ≤ n
    · exact aux m hm
    · have ht := aux n le_rfl
      rw [pref_of_bound hw] at ht
      rw [pref_of_bound (hw.trans (range_mono (by omega)))]
      omega

def slot (i : Fin n) : ℕ :=
  if 2*i.val < n then 2*i.val else 2*(n-1-i.val)+1

theorem slot_injective : Function.Injective (@slot n) := by
  intro i j h
  unfold slot at h
  split at h <;> split at h <;> omega

theorem slot_lt (i : Fin n) : slot i < n := by
  unfold slot
  split <;> omega

theorem hit_slot {j : ℕ} (hj : j < n) : ∃ i : Fin n, slot i = j := by
  by_cases he : j%2 = 0
  · refine ⟨⟨j/2,by omega⟩,?_⟩
    unfold slot
    simp only
    split <;> omega
  · refine ⟨⟨n-1-j/2,by omega⟩,?_⟩
    unfold slot
    simp only
    split <;> omega

def mark (s : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun i => if 2*i.val < n then i ∈ s else i ∉ s)

def encode (s : Finset (Fin n)) := (mark s).image slot

def decode (n : ℕ) (w : Finset ℕ) : Finset (Fin n) :=
  univ.filter (fun i => if 2*i.val < n then slot i ∈ w else slot i ∉ w)

theorem encode_bound (s : Finset (Fin n)) : encode s ⊆ range n := by
  intro j hj
  obtain ⟨i,_,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (slot_lt i)

theorem encoded_slot (s : Finset (Fin n)) (i : Fin n) :
    slot i ∈ encode s ↔ (if 2*i.val < n then i ∈ s else i ∉ s) := by
  rw [encode,mem_image]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain rfl := slot_injective h
    exact (mem_filter.mp hj).2
  · exact fun h => ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem decode_encode (s : Finset (Fin n)) : decode n (encode s) = s := by
  ext i
  simp only [decode,mem_filter,mem_univ,true_and,encoded_slot]
  split <;> simp

theorem encode_decode {w : Finset ℕ} (hw : w ⊆ range n) : encode (decode n w) = w := by
  ext j
  by_cases hj : j < n
  · obtain ⟨i,rfl⟩ := hit_slot hj
    rw [encoded_slot]
    simp only [decode,mem_filter,mem_univ,true_and]
    split <;> simp
  · exact iff_of_false (fun h => hj (mem_range.mp (encode_bound _ h)))
      (fun h => hj (mem_range.mp (hw h)))

private theorem odd_prefix (s : Finset (Fin n)) {k : ℕ} (hk : 2*k+1 ≤ n) :
    (pref (encode s) (2*k+1)).card = (first s (k+1)).card + (last sᶜ k).card := by
  rw [pref,encode,filter_image,card_image_of_injective _ slot_injective]
  have hd : Disjoint (first s (k+1)) (last sᶜ k) := by
    apply disjoint_left.mpr
    intro i ha hb
    exact (mem_compl.mp (mem_last.mp hb).1) (mem_first.mp ha).1
  rw [← card_union_of_disjoint hd]
  apply congrArg Finset.card
  ext i
  rw [Finset.mem_filter,mark,Finset.mem_filter]
  simp only [mem_univ,true_and,slot,mem_union,mem_first,mem_last,mem_compl]
  by_cases hm : i ∈ s
  · simp only [hm,not_true_eq_false,true_and,false_and,or_false]
    split <;> simp <;> omega
  · simp only [hm,not_false_eq_true,true_and,false_and,false_or]
    split <;> simp <;> omega

theorem admissible_iff_good (s : Finset (Fin n)) : Admissible s ↔ Good (encode s) := by
  rw [odd_test (encode_bound s)]
  have eq (k : ℕ) (hk : 2*k+1 ≤ n) :
      (pref (encode s) (2*k+1)).card ≤ k ↔
      (first s (k+1)).card ≤ (last s k).card := by
    rw [odd_prefix s hk]
    have := last_compl s (k := k) (by omega)
    omega
  constructor
  · intro h k hk
    exact (eq k hk).mpr (h k (by omega))
  · intro h k hk
    by_cases hm : 2*k+1 ≤ n
    · exact (eq k hm).mp (h k hm)
    let j := n-1-k
    have hj : 2*j+1 ≤ n := by unfold j; omega
    have h₁ := (eq j hj).mp (h j hj)
    have h₂ := first_last s hk.le
    have h₃ := first_last s (show j ≤ n by omega)
    rw [show n-k=j+1 by unfold j; omega] at h₂
    rw [show n-j=k+1 by unfold j; omega] at h₃
    omega

abbrev words (n : ℕ) := {w : Finset ℕ // w ⊆ range n ∧ Good w}

def admissibleEquiv (n : ℕ) : {s : Finset (Fin n) // Admissible s} ≃ words n where
  toFun s := ⟨encode s.val,encode_bound s.val,(admissible_iff_good s.val).mp s.property⟩
  invFun w := ⟨decode n w.val,(admissible_iff_good _).mpr
    (by rw [encode_decode w.property.1]; exact w.property.2)⟩
  left_inv s := Subtype.ext (decode_encode s.val)
  right_inv w := Subtype.ext (encode_decode w.property.1)

def involutionWords (n : ℕ) :
    {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Function.Involutive σ} ≃ words n :=
  (involutionEquiv n).trans (admissibleEquiv n)
end Ballot
end IncCycles
