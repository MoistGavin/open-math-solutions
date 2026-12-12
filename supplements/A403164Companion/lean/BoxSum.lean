import LayoutSum

/-! Exact finite sums with all parameters independently bounded by n. -/
namespace IncCycles.Placement
open Finset
open scoped Classical

private theorem shape_eq (a : Shape) (p q z i j h k : ℕ) :
    a = ⟨p,q,z,i,j,h,k⟩ ↔ a.p=p ∧ a.q=q ∧ a.z=z ∧ a.i=i ∧ a.j=j ∧ a.h=h ∧ a.k=k := by
  cases a
  simp

private theorem single_point {n : ℕ} (l : Fin n → Role) :
    (∑ p ∈ range (n+1), ∑ q ∈ range (n+1), ∑ h ∈ range (n+1),
    ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), piece false l ⟨p,q,z,0,0,h,k⟩) = N false l := by
  by_cases ex : ∃ σ, Matches false σ l
  case neg => simp [piece,empty_N ex]
  obtain ⟨σ,o,s,ha⟩ := ex
  obtain ⟨ei,ej,_⟩ := o.valid s ha rfl
  obtain ⟨hp,hq,hz,_,_,hh,hk⟩ := bounds l
  rw [sum_eq_single_of_mem _ hp,
    sum_eq_single_of_mem _ hq,
    sum_eq_single_of_mem _ hh,
    sum_eq_single_of_mem _ hk,
    sum_eq_single_of_mem _ hz]
  · have eq : extract l = ⟨(extract l).p,(extract l).q,(extract l).z,
        0,0,(extract l).h,(extract l).k⟩ := by
      simp [shape_eq,ei,ej]
    exact if_pos eq
  all_goals
    intro t _ ht
    simp [piece,shape_eq,Ne.symm ht]

theorem single_split (n : ℕ) :
    classCount n 1 = ∑ p ∈ range (n+1), ∑ q ∈ range (n+1), ∑ h ∈ range (n+1),
    ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), ∑ l : Fin n → Role, piece false l ⟨p,q,z,0,0,h,k⟩ := by
  rw [show classCount n 1 = ∑ l : Fin n → Role, N false l from split_layouts n false]
  calc
    _ = ∑ l : Fin n → Role, ∑ p ∈ range (n+1), ∑ q ∈ range (n+1), ∑ h ∈ range (n+1),
    ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), piece false l ⟨p,q,z,0,0,h,k⟩ :=
      sum_congr rfl fun l _ => (single_point l).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]

private theorem double_point {n : ℕ} (l : Fin n → Role) :
    (∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ p ∈ range (n+1),
    ∑ q ∈ range (n+1), ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), piece true l ⟨p,q,z,i,j,h,k⟩) = N true l := by
  obtain ⟨hp,hq,hz,hi,hj,hh,hk⟩ := bounds l
  rw [sum_eq_single_of_mem _ hi,
    sum_eq_single_of_mem _ hj,
    sum_eq_single_of_mem _ hp,
    sum_eq_single_of_mem _ hq,
    sum_eq_single_of_mem _ hh,
    sum_eq_single_of_mem _ hk,
    sum_eq_single_of_mem _ hz]
  · have eq : extract l = ⟨(extract l).p,(extract l).q,(extract l).z,
        (extract l).i,(extract l).j,(extract l).h,(extract l).k⟩ := by
      rfl
    exact if_pos eq
  all_goals
    intro t _ ht
    simp [piece,shape_eq,Ne.symm ht]

theorem double_split (n : ℕ) :
    classCount n 2 = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ p ∈ range (n+1),
    ∑ q ∈ range (n+1), ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), ∑ l : Fin n → Role, piece true l ⟨p,q,z,i,j,h,k⟩ := by
  rw [show classCount n 2 = ∑ l : Fin n → Role, N true l from split_layouts n true]
  calc
    _ = ∑ l : Fin n → Role, ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), ∑ p ∈ range (n+1),
    ∑ q ∈ range (n+1), ∑ h ∈ range (n+1), ∑ k ∈ range (n+1), ∑ z ∈ range (n+1), piece true l ⟨p,q,z,i,j,h,k⟩ :=
      sum_congr rfl fun l _ => (double_point l).symm
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun k _ => ?_
      rw [sum_comm]

end IncCycles.Placement
