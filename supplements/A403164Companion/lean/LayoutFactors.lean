import Slots

/-! Explicit evaluation of the thirteen row lengths and subset factors. -/
namespace IncCycles.Placement
open Finset

theorem length_one (a : Shape) (v : Valid false a) :
    ∑ i, length false a i = 3 + 2*(a.p+a.q+a.z) + a.h + a.k := by
  obtain ⟨hi,hj,_⟩ := v rfl
  simp [Fin.sum_univ_succ,length,slot,pick,mass,hi,hj]
  omega

theorem length_two (a : Shape) :
    ∑ i, length true a i = 6 + 2*(a.p+a.q+a.z+a.i+a.j) + a.h + a.k := by
  simp [Fin.sum_univ_succ,length,slot,pick,mass]
  omega

theorem choices_one (a : Shape) (v : Valid false a) :
    choices false a = (a.q+a.h).choose a.h * (a.p+a.k).choose a.k := by
  obtain ⟨hi,hj,_⟩ := v rfl
  simp [choices,Fin.prod_univ_succ,length,slot,pick,mass,hi,hj]
  rw [Nat.choose_symm_of_eq_add (rfl : a.q+a.h=a.q+a.h),
    Nat.choose_symm_of_eq_add (rfl : a.p+a.k=a.p+a.k)]

theorem choices_two (a : Shape) :
    choices true a = (a.i+a.j).choose a.i * (a.j+a.p).choose a.p * (a.i+a.q).choose a.q := by
  simp [choices,Fin.prod_univ_succ,length,slot,pick,mass]
  rw [Nat.add_comm a.q a.i,Nat.add_comm a.p a.j]
  ac_rfl

end IncCycles.Placement
