import FreeDiagonal

/-! The exact distribution of 3-cycles and fixed points. -/
namespace IncCycles.Stats
open Placement Finset

theorem model_parity {n : ℕ} {d : Bool} {a : Shape} (h : a ∈ models n d) :
    (count d + a.h%2 + a.k%2)%2 = n%2 := by
  obtain ⟨v,hn⟩ := model_mem.mp h
  unfold sz at hn
  cases d
  · rw [length_one a v] at hn
    change (1 + a.h%2 + a.k%2)%2 = _
    omega
  · rw [length_two] at hn
    change (2 + a.h%2 + a.k%2)%2 = _
    omega

theorem joint_same (n : ℕ) (d : Bool) (hp : n%2 = (count d)%2) :
    joint n (count d) 0 = freeCount d n ∧
    joint n (count d) 0 + joint n (count d) 2 = classCount n (count d) := by
  constructor
  · rw [joint_model,freeCount,selected,selected,sum_filter,sum_filter]
    refine sum_congr rfl fun a ha => ?_
    have h := model_parity ha
    unfold free
    split_ifs <;> omega
  · rw [joint_model,joint_model,selected,selected,sum_filter,sum_filter,
      ← sum_add_distrib,← weight_all]
    refine sum_congr rfl fun a ha => ?_
    have h := model_parity ha
    split_ifs <;> omega

theorem joint_opposite (n : ℕ) (d : Bool) (hp : n%2 ≠ (count d)%2) :
    joint n (count d) 1 = classCount n (count d) := by
  rw [joint_model,selected,sum_filter,← weight_all]
  refine sum_congr rfl fun a ha => ?_
  have h := model_parity ha
  split <;> omega

theorem free_initial (d : Bool) : freeCount d 0 = 0 := by
  have h : models 0 d = ∅ := by
    apply eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨v,hn⟩ := model_mem.mp ha
    unfold sz at hn
    cases d
    · rw [length_one a v] at hn
      omega
    · rw [length_two] at hn
      omega
  simp [freeCount,byShape,h]

theorem joint_initial : joint 0 0 0 = 1 := by
  rw [joint_sum]
  have h (t : Class 0 0) : fixed t.val = 0 := by simp [fixed,fixedIn]
  simp only [h,if_true,sum_const,card_univ,smul_eq_mul,mul_one]
  exact class_zero 0

theorem joint_support {n j k : ℕ} (h : joint n j k ≠ 0) :
    j ≤ 2 ∧ k ≤ 2 ∧ (j+k)%2 = n%2 := by
  have hj : j ≤ 2 := by
    by_contra! ht
    have b := joint_bound n j k
    rw [class_large _ _ ht] at b
    omega
  refine ⟨hj,?_⟩
  by_cases he : j = 0
  · subst j
    rw [joint_zero_formula] at h
    by_contra hh
    apply h
    refine sum_eq_zero fun s _ => ?_
    have b := card_le_univ s.val
    rw [Fintype.card_fin] at b
    split <;> omega
  obtain ⟨d,rfl⟩ : ∃ d : Bool, j = count d := by
    rcases show j = 1 ∨ j = 2 by omega with x|x
    · exact ⟨false,x⟩
    · exact ⟨true,x⟩
  rw [joint_model,selected,sum_filter] at h
  by_contra hh
  apply h
  refine sum_eq_zero fun a ha => ?_
  have e := model_parity ha
  split <;> omega

end IncCycles.Stats
