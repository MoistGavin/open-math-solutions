/-
Sorting the remaining labels after the subdiagonal has been fixed.
The linear comparison uses a convolution. One sequence need not grow
by a full factor b in its first step.
-/
import HessenbergLabels

set_option autoImplicit false
namespace HT
open Finset

variable {n b : ℕ} {a d : ℕ → ℕ}

/-- A one-unit deficit is allowed in degree one. -/
structure Grows (n b : ℕ) (d : ℕ → ℕ) : Prop where
  start : b ≤ d 1 + 1
  step : ∀ i, i+2 ≤ n → b * value b d (i+1) ≤ value b d (i+2)

theorem grows_main (n : ℕ) (h : b ≤ d 1) : Grows n b d := by
  refine ⟨by omega, fun i _ => ?_⟩
  exact (Nat.mul_le_mul_right _ h).trans (grow b d (i+1))

theorem grows_tail (h : b ≤ d 1 + 1)
    (ht : ∀ i, i+2 ≤ n → d (i+1) ≤ b * d (i+2)) : Grows n b d := by
  refine ⟨h, fun i hi => ?_⟩
  refine (Nat.mul_le_mul_right _ h).trans (grow_more ?_)
  intro j hj
  rw [one_mul]
  exact ht j (by omega)

theorem growth_conv (ha : 1 ≤ a 1) (hd : Grows n b d) (k : ℕ) (hk : k+1 ≤ n) :
    b * conv (value b d) (value b a) k ≤ conv (value b d) (value b a) (k+1) := by
  rw [conv_succ, value_zero, one_mul, conv,conv,mul_sum]
  let f := fun i => if i = 0 then value b a k else 0
  have hf : ∑ i ∈ range (k+1), f i ≤ value b a (k+1) := by
    simpa [f] using (Nat.le_mul_of_pos_left (value b a k) ha).trans (grow b a k)
  refine le_trans ?_ (Nat.add_le_add_left hf _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_assoc]
  cases i with
  | zero =>
    simp only [value_zero, Nat.zero_add, first,mul_one,Nat.sub_zero,f,if_true]
    simpa only [add_mul,one_mul] using Nat.mul_le_mul_right (value b a k) hd.start
  | succ i =>
    have hi' := mem_range.mp hi
    simp only [f,Nat.succ_ne_zero,if_false,add_zero]
    exact Nat.mul_le_mul_right _ (hd.step i (by omega))

def multiplier (n b : ℕ) (t : ℕ → ℕ) (i : Fin n) := b^i.val * t (n-1-i.val)

theorem decreasing {t : ℕ → ℕ} (h : ∀ k, k+1 ≤ n → b * t k ≤ t (k+1)) :
    Antitone (multiplier n b t) := by
  intro i j hij
  have step (k : ℕ) (hk : i.val ≤ k) (hn : k < n) :
      b^k * t (n-1-k) ≤ b^i.val * t (n-1-i.val) := by
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      refine le_trans ?_ (ih (by omega))
      rw [pow_succ,mul_assoc]
      apply Nat.mul_le_mul_left
      simpa only [show n-1-(k+1)+1 = n-1-k by omega] using h (n-1-(k+1)) (by omega)
  exact step j.val hij j.isLt

theorem split_weight (k b : ℕ) (a t : ℕ → ℕ) :
    conv (weight b a) t k = ∑ i, multiplier (k+1) b t i * row (k+1) a i := by
  simp only [conv,weight,multiplier,row,Nat.add_sub_cancel]
  rw [← Fin.sum_univ_eq_sum_range (fun i => b^i * a (i+1) * t (k-i))]
  exact sum_congr rfl fun i _ => by ring

/-- A decreasing labelling beats any other labelling with the same b
if it satisfies the stated local growth property. -/
theorem descending (ha : Labels n b a) (hd : Labels n b d) (hg : Grows n b d)
    (hdesc : Antitone (row n d)) : value b a n ≤ value b d n := by
  cases n with
  | zero => simp [value_zero]
  | succ k =>
    obtain ⟨σ,hσ⟩ := ha.reindex hd
    apply compare_of_conv
    dsimp only
    have hm := decreasing (growth_conv (ha.entry 1 (by omega) (by omega)).1 hg)
    rw [split_weight,split_weight]
    have eq : conv (value b a) (value b d) = conv (value b d) (value b a) :=
      funext (conv_comm _ _)
    rw [eq]
    simpa only [hσ] using (hm.monovary hdesc).sum_mul_comp_perm_le_sum_mul (σ:=σ)

/-- The corresponding increasing labelling minimizes the permanent. -/
theorem ascending (ha : Labels n b a) (hd : Labels n b d) (hg : Grows n b d)
    (hasc : Monotone (row n d)) : value b d n ≤ value b a n := by
  cases n with
  | zero => simp [value_zero]
  | succ k =>
    obtain ⟨σ,hσ⟩ := ha.reindex hd
    apply compare_of_conv
    dsimp only
    have hm := decreasing (growth_conv (ha.entry 1 (by omega) (by omega)).1 hg)
    rw [split_weight,split_weight]
    simpa only [hσ] using (hm.antivary hasc).sum_mul_le_sum_mul_comp_perm (σ:=σ)

end HT
