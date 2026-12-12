import FixedInvolutions

/-! Weight the shape sum by any predicate on the sizes. -/
namespace IncCycles.Stats
open Placement Finset
open scoped Classical

def box (n : ℕ) : Finset Shape :=
  (range (n+1)).biUnion fun p =>
  (range (n+1)).biUnion fun q =>
  (range (n+1)).biUnion fun z =>
  (range (n+1)).biUnion fun i =>
  (range (n+1)).biUnion fun j =>
  (range (n+1)).biUnion fun h =>
  (range (n+1)).image fun k => ⟨p,q,z,i,j,h,k⟩

def sz (d : Bool) (a : Shape) := ∑ i, Placement.length d a i

noncomputable def models (n : ℕ) (d : Bool) :=
  (box n).filter fun a => Valid d a ∧ sz d a = n

noncomputable def wt (d : Bool) (a : Shape) := choices d a * Corner.K a.p a.q a.z

noncomputable def byShape (d : Bool) (n : ℕ) (P : Shape → Prop) :=
  ∑ a ∈ (models n d).filter P, wt d a

variable {n : ℕ} {a : Shape} {d : Bool}

theorem box_mem : a ∈ box n ↔ a.p ≤ n ∧ a.q ≤ n ∧ a.z ≤ n ∧
    a.i ≤ n ∧ a.j ≤ n ∧ a.h ≤ n ∧ a.k ≤ n := by
  cases a
  simp [box]

theorem extract_box (l : Fin n → Role) : extract l ∈ box n := by
  rw [box_mem]
  simpa only [mem_range,Nat.lt_succ_iff] using bounds l

theorem model_mem : a ∈ models n d ↔ Valid d a ∧ sz d a = n := by
  rw [models,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨v,hn⟩ := h
  rw [box_mem]
  unfold sz at hn
  cases d
  · rw [length_one a v] at hn
    obtain ⟨e,f,_⟩ := v rfl
    omega
  · rw [length_two] at hn
    omega

theorem weight_layouts (n : ℕ) (d : Bool) (P : Shape → Prop) :
    byShape d n P = ∑ l : Fin n → Role, if P (extract l) then N d l else 0 := by
  have byone (l : Fin n → Role) :
      (∑ a ∈ box n, if P a then piece d l a else 0) =
      if P (extract l) then N d l else 0 := by
    rw [sum_eq_single_of_mem (extract l) (extract_box l)]
    · simp [piece]
    · intro a _ ha
      simp [piece,Ne.symm ha]
  simp_rw [← byone]
  rw [sum_comm,byShape,models,sum_filter,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_irrel,piece_sum]
  unfold sz wt
  split_ifs <;> simp_all

theorem weight_all (d : Bool) (n : ℕ) :
    (∑ a ∈ models n d, wt d a) = classCount n (count d) := by
  have h := weight_layouts n d (fun _ => True)
  rw [byShape,sum_filter] at h
  simp only [if_true] at h
  exact h.trans (split_layouts n d).symm

theorem joint_model (n : ℕ) (d : Bool) (k : ℕ) :
    joint n (count d) k = byShape d n (fun a => a.h%2 + a.k%2 = k) := by
  rw [joint_sum,weight_layouts,← Equiv.sum_comp (layouts d n),Fintype.sum_sigma]
  refine sum_congr rfl fun l _ => ?_
  have h (s : {σ : Equiv.Perm (Fin n) // Matches d σ l}) :
      fixed ((layouts d n) ⟨l,s⟩).val = (extract l).h%2 + (extract l).k%2 :=
    fixed_layout s.property
  simp only [h,sum_const,card_univ,smul_eq_mul,N]
  split <;> simp

end IncCycles.Stats
