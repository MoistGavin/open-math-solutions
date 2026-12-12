/-
A valid labelling uses 1,…,n+1 on the subdiagonal and the n diagonals
starting in the first row, with no repeats. Only the indicated range of a
is used. Swapping two labels can move b as far as the main diagonal permits.
-/
import HessenbergComparison
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
namespace HT
open Finset

structure Labels (n b : ℕ) (a : ℕ → ℕ) : Prop where
  base : 1 ≤ b ∧ b ≤ n+1
  entry : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ a i ∧ a i ≤ n+1 ∧ a i ≠ b
  distinct : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → a i = a j → i = j

variable {n b c : ℕ} {a d : ℕ → ℕ}

def row (n : ℕ) (a : ℕ → ℕ) (i : Fin n) := a (i.val+1)

def inventory (n b : ℕ) := (Icc 1 (n+1)).erase b

def Labels.label (h : Labels n b a) (i : Fin n) : ↥(inventory n b) :=
  ⟨row n a i, by
    have e := h.entry (i.val+1) (by omega) (by omega)
    exact mem_erase.mpr ⟨e.2.2, mem_Icc.mpr ⟨e.1,e.2.1⟩⟩⟩

/-- In particular all labels other than the subdiagonal occur in the row. -/
theorem Labels.complete (h : Labels n b a) : Function.Bijective h.label := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j e
    have hi := congrArg Subtype.val e
    have v := h.distinct (i.val+1) (j.val+1) (by omega) (by omega) (by omega) (by omega) hi
    exact Fin.ext (by omega)
  · rw [Fintype.card_fin, Fintype.card_coe,inventory,card_erase_of_mem (mem_Icc.mpr h.base),
      Nat.card_Icc]
    omega

theorem Labels.reindex (ha : Labels n b a) (hd : Labels n b d) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, row n d (σ i) = row n a i := by
  let u := Equiv.ofBijective ha.label ha.complete
  let v := Equiv.ofBijective hd.label hd.complete
  exact ⟨u.trans v.symm, fun i => congrArg Subtype.val (v.apply_symm_apply (u i))⟩

def exchange (b c : ℕ) (a : ℕ → ℕ) : ℕ → ℕ := fun i => Equiv.swap b c (a i)

theorem Labels.exchange (h : Labels n b a) (hc : 1 ≤ c ∧ c ≤ n+1) :
    Labels n c (HT.exchange b c a) := by
  refine ⟨hc, ?_, ?_⟩
  · intro i hi hn
    have e := h.entry i hi hn
    simp only [HT.exchange, Equiv.swap_apply_def, if_neg e.2.2]
    split <;> have := h.base <;> omega
  · intro i j hi hi' hj hj' he
    exact h.distinct i j hi hi' hj hj' ((Equiv.swap b c).injective he)

theorem mul_power {i : ℕ} (h : b ≤ c) (hi : 0 < i) :
    b^i * c ≤ c^i * b := by
  cases i with
  | zero => omega
  | succ i =>
    rw [pow_succ,pow_succ,mul_assoc,mul_assoc,mul_comm b c]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h i)

/-- The label we take for the subdiagonal must be off the main diagonal. -/
theorem promote (h : Labels n b a) (hc : b ≤ c) (h1 : a 1 ≠ c) :
    value b a n ≤ value c (exchange b c a) n := by
  apply value_mono
  intro i hi
  have e := h.entry (i+1) (by omega) (by omega)
  simp only [weight,exchange,Equiv.swap_apply_def,if_neg e.2.2]
  split
  · rename_i he
    rw [he]
    exact mul_power hc (by by_contra h0; apply h1; simpa [show i=0 by omega] using he)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc i)

theorem demote (h : Labels n b a) (hc : c ≤ b) (h1 : a 1 ≠ c) :
    value c (exchange b c a) n ≤ value b a n := by
  apply value_mono
  intro i hi
  have e := h.entry (i+1) (by omega) (by omega)
  simp only [weight,exchange,Equiv.swap_apply_def,if_neg e.2.2]
  split
  · rename_i he
    rw [he]
    exact mul_power hc (by by_contra h0; apply h1; simpa [show i=0 by omega] using he)
  · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc i)

end HT
