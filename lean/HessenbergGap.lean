/-
A strict integral version of rearrangement for the minimum in A403329.
Every out-of-order row with subdiagonal 1 costs at least three.
-/
import HessenbergMinimum
import Mathlib.Order.Preorder.Finite

set_option autoImplicit false
namespace HT
open Finset

private def ramp (n : ℕ) (i : Fin n) := n-1-i.val

private theorem strict_cost {n : ℕ} {a : ℕ → ℕ} (ha : Labels n 1 a)
    (hne : row n a ≠ row n low) :
    (∑ i, ramp n i * row n low i) + 1 ≤ ∑ i, ramp n i * row n a i := by
  obtain ⟨σ,hσ⟩ := ha.reindex (low_labels n)
  have hr : Antitone (ramp n) := by intro i j h; unfold ramp; omega
  have hl : Monotone (row n low) := by intro i j h; unfold row low; omega
  have h₁ := (hr.antivary hl).sum_mul_le_sum_mul_comp_perm (σ:=σ)
  have h₂ := (hr.antivary hl).sum_mul_eq_sum_mul_comp_perm_iff (σ:=σ)
  simp only [hσ] at h₁ h₂
  apply Nat.succ_le_of_lt
  apply lt_of_le_of_ne h₁
  intro he
  have h := h₂.mp he.symm
  have hσm : StrictMono σ := by
    intro i j hij
    by_contra hn
    have ne := σ.injective.ne (ne_of_lt hij)
    have lt : σ j < σ i := by omega
    have bad := h (i:=j) (j:=i) (by simp only [Function.comp_apply,row,low]; omega)
    unfold ramp at bad
    omega
  have e := hσm.eq_id
  apply hne
  funext i
  rw [← hσ i, show σ i = i from congrFun e i]

private theorem step_three {a : ℕ → ℕ} (ha : 2 ≤ a 1) (k : ℕ) :
    conv small (value 1 a) k + 3 ≤ conv small (value 1 a) (k+1) := by
  have hp (j : ℕ) : 1 ≤ value 1 a j := by
    induction j with
    | zero => rw [value_zero]
    | succ j ih =>
      exact le_trans (show 1 ≤ 2*1 by decide)
        ((Nat.mul_le_mul ha ih).trans (grow 1 a j))
  have hv := (Nat.mul_le_mul ha (hp k)).trans (grow 1 a k)
  have he : 1 ≤ conv small (value 1 a) k := by
    rw [conv, sum_range_succ']
    simp only [small_zero,one_mul,Nat.sub_zero]
    exact (hp k).trans (Nat.le_add_left _ _)
  have hm : 2 * conv small (value 1 a) k ≤ conv (fun i => small (i+1)) (value 1 a) k := by
    rw [conv,conv,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (grow 1 low i)
  rw [conv_succ,small_zero,one_mul]
  omega

private theorem offset {t : ℕ → ℕ} (h : ∀ i, t i + 3 ≤ t (i+1)) :
    Monotone (fun i => t i - 3*i) ∧ ∀ i, 3*i ≤ t i := by
  constructor
  · apply monotone_nat_of_le_succ
    intro i
    have := h i
    omega
  · intro i
    induction i with
    | zero => simp
    | succ i ih => have := h i; omega

private theorem gain {n : ℕ} {a : ℕ → ℕ} (ha : Labels n 1 a)
    (hne : row n a ≠ row n low) {t : ℕ → ℕ} (h : ∀ i, t i + 3 ≤ t (i+1)) :
    (∑ i, multiplier n 1 t i * row n low i) + 3 ≤ ∑ i, multiplier n 1 t i * row n a i := by
  obtain ⟨σ,hσ⟩ := ha.reindex (low_labels n)
  let f (i : Fin n) := t (ramp n i) - 3 * ramp n i
  have hf : Antitone f := by
    intro i j hij
    exact (offset h).1 (show ramp n j ≤ ramp n i by unfold ramp; omega)
  have hl : Monotone (row n low) := by intro i j hij; unfold row low; omega
  have hc := (hf.antivary hl).sum_mul_le_sum_mul_comp_perm (σ:=σ)
  simp only [hσ] at hc
  have split (r : Fin n → ℕ) :
      ∑ i, multiplier n 1 t i * r i =
        (∑ i, f i * r i) + 3 * ∑ i, ramp n i * r i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← add_mul]
    simp only [multiplier,one_pow,one_mul,f,Nat.sub_add_cancel ((offset h).2 _),ramp]
  rw [split,split]
  have := strict_cost ha hne
  omega

theorem row_gap {n : ℕ} {a : ℕ → ℕ} (hn : 1 ≤ n) (ha : Labels n 1 a)
    (hne : row n a ≠ row n low) : small n + 3 ≤ value 1 a n := by
  obtain _|k := n
  · omega
  have hp := ha.entry 1 le_rfl hn
  have hg := gain ha hne (step_three (a:=a) (by omega))
  rw [← split_weight,← split_weight] at hg
  have e := mix 1 1 low a k
  change small (k+1) + conv (weight 1 a) (conv small (value 1 a)) k =
    value 1 a (k+1) + conv (weight 1 low) (conv small (value 1 a)) k at e
  omega

end HT
