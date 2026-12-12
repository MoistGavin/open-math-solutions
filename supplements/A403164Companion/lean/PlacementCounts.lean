import BoxSum
import ShapeSeries

/-! Both finite placement identities, for every size including zero. -/
namespace IncCycles.Placement
open Finset Series
open scoped Classical

private theorem single_weight (n p q h k z : ℕ) :
    (∑ l : Fin n → Role, piece false l ⟨p,q,z,0,0,h,k⟩) =
      if p = 0 ∨ q = 0 then
        (q+h).choose h * ((p+k).choose k *
          (if 3+2*(p+q+z)+h+k = n then Corner.K p q z else 0))
      else 0 := by
  let a : Shape := ⟨p,q,z,0,0,h,k⟩
  have e : Valid false a ↔ p = 0 ∨ q = 0 := by simp [Valid,a]
  rw [piece_sum]
  by_cases he : p = 0 ∨ q = 0
  · have v := e.mpr he
    rw [if_pos v,if_pos he,length_one a v,choices_one a v]
    simp only [a]
    split <;> simp [mul_assoc]
  · rw [if_neg he,if_neg (mt e.mp he)]

theorem class_one (n : ℕ) : classCount n 1 = oneCount n := by
  rw [single_split,oneCount]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp_rw [single_weight]
  split <;> simp [*,mul_sum]

private theorem double_weight (n i j p q h k z : ℕ) :
    (∑ l : Fin n → Role, piece true l ⟨p,q,z,i,j,h,k⟩) =
      (i+j).choose i * ((j+p).choose p * ((i+q).choose q *
        (if 6+2*(p+q+z+i+j)+h+k = n then Corner.K p q z else 0))) := by
  have v : Valid true ⟨p,q,z,i,j,h,k⟩ := by simp [Valid]
  rw [piece_sum,if_pos v,length_two,choices_two]
  dsimp only
  split <;> simp [mul_assoc]

theorem class_two (n : ℕ) : classCount n 2 = twoCount n := by
  rw [double_split,twoCount]
  simp only [double_weight,mul_sum]

end IncCycles.Placement
