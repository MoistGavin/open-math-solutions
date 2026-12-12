import RunCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic

/-!
# Positive compositions counted by Pascal's recurrence

A positive row of length r+1 and total a+1 either begins with a 1,
which can be removed, or begins with a larger entry, which can be decreased.
-/

namespace Run.Row

variable {r a : ℕ}

theorem card_empty (I : Type) [Fintype I] [IsEmpty I] (a : ℕ) :
    Nat.card (Row I a) = if a = 0 then 1 else 0 := by
  split
  · subst a
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun _ _ => ext fun i => isEmptyElim i⟩,
      ⟨⟨fun _ => 1, fun _ => Nat.zero_lt_one, by simp⟩⟩⟩
  · rename_i ha
    apply Finite.card_eq_zero_iff.mpr
    refine ⟨fun x => ha ?_⟩
    exact x.total.symm.trans (by simp)

theorem card_zero (I : Type) [Fintype I] [Nonempty I] : Nat.card (Row I 0) = 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact Finite.card_eq_zero_iff.mpr ⟨fun x => (Nat.not_le.mpr (x.positive i)) (x.len_le i)⟩

private def prepend (x : Row (Fin r) a) : Row (Fin (r+1)) (a+1) where
  len := Fin.cons 1 x.len
  positive i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using x.positive j
  total := by simp [Fin.sum_univ_succ, x.total, Nat.add_comm]

private def bump (x : Row (Fin (r+1)) a) : Row (Fin (r+1)) (a+1) where
  len := Fin.cons (x.len 0 + 1) (fun i => x.len i.succ)
  positive i := by
    cases i using Fin.cases with
    | zero => simp
    | succ j => simpa using x.positive j.succ
  total := by
    have hx := x.total
    rw [Fin.sum_univ_succ] at hx
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    omega

private theorem split_first :
    Function.Bijective (Sum.elim (prepend (r := r) (a := a)) (bump (r := r))) := by
  constructor
  · rintro (x | x) (y | y) h
    · apply congrArg Sum.inl
      apply ext
      intro i
      have ht := congrArg (fun z : Row (Fin (r+1)) (a+1) => z.len i.succ) h
      simpa [prepend] using ht
    · have ht := congrArg (fun z : Row (Fin (r+1)) (a+1) => z.len 0) h
      simp [prepend, bump] at ht
      have hy := y.positive 0
      omega
    · have ht := congrArg (fun z : Row (Fin (r+1)) (a+1) => z.len 0) h
      simp [prepend, bump] at ht
      have hx := x.positive 0
      omega
    · apply congrArg Sum.inr
      apply ext
      intro i
      have ht := congrArg (fun z : Row (Fin (r+1)) (a+1) => z.len i) h
      cases i using Fin.cases <;> simpa [bump] using ht
  · intro x
    have ht := x.total
    rw [Fin.sum_univ_succ] at ht
    by_cases ho : x.len 0 = 1
    · let y : Row (Fin r) a := ⟨fun i => x.len i.succ, fun i => x.positive i.succ, by omega⟩
      refine ⟨Sum.inl y, ext ?_⟩
      intro i
      cases i using Fin.cases <;> simp [prepend, y, ho]
    · have hx := x.positive 0
      let y : Row (Fin (r+1)) a := {
        len := Fin.cons (x.len 0 - 1) (fun i => x.len i.succ)
        positive := by
          intro i
          cases i using Fin.cases with
          | zero => rw [Fin.cons_zero]; omega
          | succ j => simpa using x.positive j.succ
        total := by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega }
      refine ⟨Sum.inr y, ext ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => simp [bump, y, Nat.sub_add_cancel hx]
      | succ j => simp [bump, y]

theorem card_succ (r a : ℕ) :
    Nat.card (Row (Fin (r+1)) (a+1)) =
      Nat.card (Row (Fin r) a) + Nat.card (Row (Fin (r+1)) a) := by
  rw [← Nat.card_sum]
  exact Nat.card_congr (Equiv.ofBijective _ split_first).symm

theorem card_fin (r a : ℕ) : Nat.card (Row (Fin (r+1)) (a+1)) = a.choose r := by
  induction a generalizing r with
  | zero =>
    cases r with
    | zero => rw [card_succ, card_empty, card_zero]; rfl
    | succ r => rw [card_succ, card_zero, card_zero, Nat.choose_zero_succ]
  | succ a ih =>
    rw [card_succ, ih]
    cases r with
    | zero => simp [card_empty]
    | succ r => rw [ih, Nat.choose_succ_succ]

theorem card (I : Type) [Fintype I] (a : ℕ) (hi : 0 < Fintype.card I) (ha : 0 < a) :
    Nat.card (Row I a) = Nat.choose (a-1) (Fintype.card I-1) := by
  rw [Nat.card_congr (relabel (Fintype.equivFin I).symm (a := a))]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hr, card_fin]; rfl

end Run.Row
