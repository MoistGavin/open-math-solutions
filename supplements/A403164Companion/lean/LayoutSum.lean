import Interleave
import LayoutFactors
import LocalCount

/-! Splitting the sum over layouts by its seven numerical parameters. -/
namespace IncCycles.Placement
open Finset
open scoped Classical

noncomputable def N (d : Bool) {n : ℕ} (l : Fin n → Role) :=
  Fintype.card {σ : Equiv.Perm (Fin n) // Matches d σ l}

noncomputable def piece (d : Bool) {n : ℕ} (l : Fin n → Role) (a : Shape) :=
  if extract l = a then N d l else 0

theorem empty_N {d : Bool} {n : ℕ} {l : Fin n → Role}
    (h : ¬∃ σ, Matches d σ l) : N d l = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun s => h ⟨s.val,s.property⟩⟩

theorem piece_eq {n : ℕ} (d : Bool) (l : Fin n → Role) (a : Shape) :
    piece d l a =
      if Valid d a ∧ Arranged d a l then Corner.K a.p a.q a.z else 0 := by
  by_cases h : Valid d a ∧ Arranged d a l
  · have o := h.2.2.layout h.1 h.2.1
    rw [piece,if_pos h.2.2.extract_eq,if_pos h]
    exact local_count o h.2.2 h.1
  rw [if_neg h,piece]
  split
  next he =>
    apply empty_N
    rintro ⟨σ,o,s,ha⟩
    subst a
    exact h ⟨o.valid s ha,o.ordered,o.sizes s⟩
  rfl

theorem piece_sum (n : ℕ) (d : Bool) (a : Shape) :
    (∑ l : Fin n → Role, piece d l a) =
      if Valid d a then
        (if (∑ i, length d a i) = n then choices d a else 0) * Corner.K a.p a.q a.z
      else 0 := by
  simp_rw [piece_eq]
  by_cases h : Valid d a
  · rw [if_pos h,← arranged_count,Fintype.card_subtype]
    simp only [h,true_and]
    rw [← sum_filter,sum_const,smul_eq_mul]
  · simp [h]

theorem occ_bound {n : ℕ} (l : Fin n → Role) (u : Role) : occ l u ≤ n := by
  have h := card_filter_le univ (fun x => l x = u)
  rw [card_univ,Fintype.card_fin] at h
  exact h

theorem bounds {n : ℕ} (l : Fin n → Role) :
    (extract l).p ∈ range (n+1) ∧ (extract l).q ∈ range (n+1) ∧
    (extract l).z ∈ range (n+1) ∧ (extract l).i ∈ range (n+1) ∧
    (extract l).j ∈ range (n+1) ∧ (extract l).h ∈ range (n+1) ∧
    (extract l).k ∈ range (n+1) := by
  simp only [extract,mem_range,Nat.lt_succ_iff]
  exact ⟨occ_bound _ _,occ_bound _ _,(Nat.sub_le _ _).trans (occ_bound l .L),
    occ_bound _ _,occ_bound _ _,occ_bound _ _,occ_bound _ _⟩

end IncCycles.Placement
