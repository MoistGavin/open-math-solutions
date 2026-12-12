import BallotEncoding
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Counting the ballot prefixes, and hence 123-avoiding involutions. -/
namespace IncCycles.Ballot
open Finset
open scoped Classical

noncomputable def family (n : ℕ) := (range n).powerset.filter Good
noncomputable def layer (n d : ℕ) := (family n).filter fun w => w.card = d

@[simp] theorem mem_family {w : Finset ℕ} {n : ℕ} :
    w ∈ family n ↔ w ⊆ range n ∧ Good w := by simp [family]

@[simp] theorem mem_layer {w : Finset ℕ} {n d : ℕ} :
    w ∈ layer n d ↔ w ⊆ range n ∧ Good w ∧ w.card = d := by
  simp [layer,and_assoc]

theorem layer_zero (n : ℕ) : (layer n 0).card = 1 := by
  have h : layer n 0 = {∅} := by
    ext w
    rw [mem_layer,mem_singleton,card_eq_zero]
    exact ⟨fun e => e.2.2,fun e => by subst w; simp [Good,pref]⟩
  rw [h,card_singleton]

private theorem good_insert {n : ℕ} {w : Finset ℕ} (hw : w ⊆ range n)
    (hg : Good w) (h : 2*(w.card+1) ≤ n+1) : Good (insert n w) := by
  intro k
  by_cases hk : k ≤ n
  · have he : pref (insert n w) k = pref w k := by
      ext i
      simp only [mem_pref,mem_insert]
      exact ⟨fun a => ⟨a.1.resolve_left (by omega),a.2⟩,
        fun a => ⟨.inr a.1,a.2⟩⟩
    rw [he]
    exact hg k
  · have ht := card_le_card (filter_subset (fun i => i < k) (insert n w))
    have hn : n ∉ w := fun e => Nat.lt_irrefl n (mem_range.mp (hw e))
    rw [card_insert_of_notMem hn] at ht
    unfold pref
    omega

private theorem good_erase {w : Finset ℕ} (h : Good w) (i : ℕ) : Good (w.erase i) := by
  intro k
  exact le_trans (Nat.mul_le_mul_left 2
    (card_le_card (filter_subset_filter _ (erase_subset _ _)))) (h k)

private theorem upper_step {n d : ℕ} (hd : 2*(d+1) ≤ n+1) :
    ((layer (n+1) (d+1)).filter (fun w => n ∈ w)).card = (layer n d).card := by
  symm
  apply card_bij (fun w _ => insert n w)
  · intro w hw
    obtain ⟨hb,hg,he⟩ := mem_layer.mp hw
    have hn : n ∉ w := fun e => Nat.lt_irrefl n (mem_range.mp (hb e))
    rw [mem_filter,mem_layer,card_insert_of_notMem hn,he]
    refine ⟨⟨?_,good_insert hb hg (by omega),rfl⟩,mem_insert_self ..⟩
    intro i hi
    rcases mem_insert.mp hi with rfl | hm
    · exact mem_range.mpr (by omega)
    · exact mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp (hb hm)))
  · intro w hw t ht he
    have nw : n ∉ w := fun e => Nat.lt_irrefl n (mem_range.mp ((mem_layer.mp hw).1 e))
    have nt : n ∉ t := fun e => Nat.lt_irrefl n (mem_range.mp ((mem_layer.mp ht).1 e))
    have eq := congrArg (fun s : Finset ℕ => s.erase n) he
    simpa only [erase_insert nw,erase_insert nt] using eq
  · intro w hw
    rw [mem_filter,mem_layer] at hw
    obtain ⟨⟨hb,hg,he⟩,hn⟩ := hw
    refine ⟨w.erase n,mem_layer.mpr ⟨?_,good_erase hg n,?_⟩,insert_erase hn⟩
    · intro i hi
      obtain ⟨hne,hm⟩ := mem_erase.mp hi
      exact mem_range.mpr (by have := mem_range.mp (hb hm); omega)
    · rw [card_erase_of_mem hn,he,Nat.add_sub_cancel]

private theorem lower_step (n d : ℕ) :
    (layer (n+1) d).filter (fun w => n ∉ w) = layer n d := by
  ext w
  rw [mem_filter,mem_layer,mem_layer]
  constructor
  · rintro ⟨⟨hb,hg,he⟩,hn⟩
    refine ⟨?_,hg,he⟩
    intro i hi
    have := mem_range.mp (hb hi)
    have hne : i ≠ n := fun e => hn (e ▸ hi)
    exact mem_range.mpr (by omega)
  · rintro ⟨hb,hg,he⟩
    exact ⟨⟨hb.trans (range_mono (by omega)),hg,he⟩,
      fun e => Nat.lt_irrefl n (mem_range.mp (hb e))⟩

theorem layer_step {n d : ℕ} (hd : 2*(d+1) ≤ n+1) :
    (layer (n+1) (d+1)).card = (layer n d).card + (layer n (d+1)).card := by
  have h := card_filter_add_card_filter_not (s := layer (n+1) (d+1)) (fun w => n ∈ w)
  rw [upper_step hd,lower_step] at h
  exact h.symm

theorem layer_add (n d : ℕ) (hd : 2*d ≤ n+1) :
    (layer n d).card + n.choose (n+1-d) = n.choose d := by
  by_cases e : n < 2*d
  · have he : layer n d = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hb,hg,hc⟩ := mem_layer.mp hw
      have := hg n
      rw [pref_of_bound hb,hc] at this
      omega
    rw [he,card_empty,zero_add,show n+1-d=d by omega]
  induction n generalizing d with
  | zero =>
    rw [show d=0 by omega,layer_zero]
    decide
  | succ n ih =>
    cases d with
    | zero => rw [layer_zero,Nat.sub_zero,Nat.choose_succ_self,Nat.choose_zero_right]
    | succ d =>
      have h₁ := ih d (by omega) (by omega)
      have h₂ : (layer n (d+1)).card + n.choose (n+1-(d+1)) = n.choose (d+1) := by
        by_cases he : n < 2*(d+1)
        · have hem : layer n (d+1) = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro w hw
            obtain ⟨hb,hg,hc⟩ := mem_layer.mp hw
            have := hg n
            rw [pref_of_bound hb,hc] at this
            omega
          rw [hem,card_empty,zero_add,show n+1-(d+1)=d+1 by omega]
        · exact ih _ (by omega) he
      rw [layer_step (by omega),show n+1+1-(d+1) = n+1-(d+1)+1 by omega,
        Nat.choose_succ_succ' n (n+1-(d+1)),Nat.choose_succ_succ' n d]
      rw [show n+1-d=n+1-(d+1)+1 by omega] at h₁
      omega

theorem sum_layers (n m : ℕ) (hm : 2*m ≤ n) :
    (∑ d ∈ range (m+1), (layer n d).card) = n.choose m := by
  induction m with
  | zero => rw [sum_range_one,layer_zero,Nat.choose_zero_right]
  | succ m ih =>
    have h := layer_add n (m+1) (by omega)
    rw [show n+1-(m+1)=n-m by omega,Nat.choose_symm (by omega)] at h
    rw [sum_range_succ,ih (by omega),add_comm,h]

theorem card_family (n : ℕ) : (family n).card = n.choose (n/2) := by
  have hm : Set.MapsTo Finset.card (↑(family n) : Set (Finset ℕ))
      (↑(range (n/2+1)) : Set ℕ) := by
    intro w hw
    obtain ⟨hb,hg⟩ := mem_family.mp hw
    have := hg n
    rw [pref_of_bound hb] at this
    exact mem_range.mpr (by omega)
  rw [card_eq_sum_card_fiberwise hm]
  exact sum_layers n (n/2) (by omega)

def familyEquiv (n : ℕ) : words n ≃ ↥(family n) where
  toFun w := ⟨w.val,mem_family.mpr w.property⟩
  invFun w := ⟨w.val,mem_family.mp w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem involution_count (n : ℕ) :
    Fintype.card {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Function.Involutive σ} =
      n.choose (n/2) :=
  (Fintype.card_congr ((involutionWords n).trans (familyEquiv n))).trans
    ((Fintype.card_coe (family n)).trans (card_family n))

end IncCycles.Ballot
