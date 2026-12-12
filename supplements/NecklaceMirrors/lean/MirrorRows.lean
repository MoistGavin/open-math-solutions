import MirrorParity
import RunPositive

/-! Reflection-fixed rows with prescribed parity at each fixed run are
equivalent to ordinary positive compositions on the orbit representatives. -/

namespace Mirror

variable {r a b m q : ℕ} [NeZero r]

abbrev FixedRow (s : ZMod r) (a : ℕ) :=
  {x : Run.Row (ZMod r) a // ∀ i, x.len (s-i) = x.len i}

abbrev Sector (s : ZMod r) (a q : ℕ) :=
  {x : FixedRow s a // oddCount s x.val.len = q * fixedCount s}

variable {s : ZMod r}

theorem sector_parity (x : Sector s a q) (hq : q ≤ 1) (i : ZMod r) (hi : s = i+i) :
    x.val.val.len i % 2 = q := by
  have h := x.property
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
  · have hz := h.trans (zero_mul _)
    exact uniform_even hz i hi
  · have hz := h.trans (one_mul _)
    exact uniform_odd hz i hi

def unfoldLen (q : ℕ) (y : Run.Row (Reps s) m) (i : ZMod r) : ℕ :=
  if s = i+i then 2 * y.len (rep s i) - q else y.len (rep s i)

theorem unfold_symm (q : ℕ) (y : Run.Row (Reps s) m) (i : ZMod r) :
    unfoldLen q y (s-i) = unfoldLen q y i := by
  simp only [unfoldLen, rep_symm, fixed_symm]

theorem unfold_count (hq : q ≤ 1) (y : Run.Row (Reps s) m) :
    oddCount s (unfoldLen q y) = q * fixedCount s := by
  unfold fixedCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := y.positive (rep s i)
  unfold unfoldLen
  split_ifs <;> simp only [mul_one, mul_zero]
  omega

theorem half_unfold (hq : q ≤ 1) (y : Run.Row (Reps s) m) (i : Reps s) :
    half s (unfoldLen q y) i.val = y.len i := by
  have hp := y.positive i
  unfold half unfoldLen
  rw [rep_self]
  split <;> omega

def foldRow (h : a + q * fixedCount s = 2*m) (x : Sector s a q) :
    Run.Row (Reps s) m where
  len i := half s x.val.val.len i.val
  positive i := by
    have hp := x.val.val.positive i.val
    unfold half
    split <;> omega
  total := by
    have hs := half_sum s x.val.val.len x.val.property
    rw [x.val.val.total, x.property, h] at hs
    omega

def unfoldRow (hq : q ≤ 1) (h : a + q * fixedCount s = 2*m) (y : Run.Row (Reps s) m) :
    Sector s a q := by
  have ht : ∑ i, unfoldLen q y i = a := by
    have hs := half_sum s (unfoldLen q y) (unfold_symm q y)
    simp only [half_unfold hq, y.total, unfold_count hq] at hs
    omega
  have hp (i : ZMod r) : 0 < unfoldLen q y i := by
    have hy := y.positive (rep s i)
    unfold unfoldLen
    split <;> omega
  exact ⟨⟨⟨unfoldLen q y, hp, ht⟩, unfold_symm q y⟩, unfold_count hq y⟩

theorem rep_len (x : FixedRow s a) (i : ZMod r) : x.val.len (rep s i).val = x.val.len i := by
  unfold rep
  split
  · rfl
  · exact x.property i

def rowEquiv (hq : q ≤ 1) (h : a + q * fixedCount s = 2*m) :
    Sector s a q ≃ Run.Row (Reps s) m where
  toFun := foldRow h
  invFun := unfoldRow hq h
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    refine Run.Row.ext fun i => ?_
    change unfoldLen q (foldRow h x) i = x.val.val.len i
    change (if s = i+i then 2 * half s x.val.val.len (rep s i).val - q
      else half s x.val.val.len (rep s i).val) = _
    by_cases hi : s = i+i
    · have hp := sector_parity x hq i hi
      rw [if_pos hi, rep_fixed hi, half, if_pos hi]
      omega
    · have hf : ¬s = (rep s i).val + (rep s i).val := by
        unfold rep
        split
        · exact hi
        · exact (fixed_symm s i).not.mpr hi
      rw [if_neg hi, half, if_neg hf, rep_len x.val]
  right_inv y := Run.Row.ext fun i => half_unfold hq y i

theorem sector_card (hq : q ≤ 1) (h : a + q * fixedCount s = 2*m) (hm : 0 < m) :
    Nat.card (Sector s a q) = comp m (Fintype.card (Reps s)) := by
  have hr := NeZero.pos r
  have hh := reps_card s
  rw [Nat.card_congr (rowEquiv hq h), Run.Row.card _ _ (by omega) hm]
  rfl

end Mirror
