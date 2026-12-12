import FixedModels

/-! In each nonzero class at least one diagonal has no interleaved
off-diagonal points. Appending a point there preserves the shape weight. -/
namespace IncCycles.Stats
open Placement Finset
open scoped Classical

def free (d : Bool) (a : Shape) := if d = true ∨ a.q = 0 then a.h else a.k
def grow (d : Bool) (a : Shape) :=
  if d = true ∨ a.q = 0 then {a with h := a.h+1} else {a with k := a.k+1}
def shrink (d : Bool) (a : Shape) :=
  if d = true ∨ a.q = 0 then {a with h := a.h-1} else {a with k := a.k-1}

variable {a : Shape} {d : Bool} {n : ℕ}

theorem free_grow (d : Bool) (a : Shape) : free d (grow d a) = free d a + 1 := by
  unfold free grow
  split <;> simp_all

theorem shrink_grow (d : Bool) (a : Shape) : shrink d (grow d a) = a := by
  unfold shrink grow
  split <;> simp_all

theorem grow_shrink (h : 0 < free d a) : grow d (shrink d a) = a := by
  unfold free at h
  unfold grow shrink
  split at h <;> simp_all
  · rw [Nat.sub_add_cancel (show 1 ≤ a.h from h)]
  · rw [Nat.sub_add_cancel (show 1 ≤ a.k from h)]

theorem valid_grow : Valid d (grow d a) ↔ Valid d a := by
  unfold grow
  split <;> rfl

theorem grow_size (v : Valid d a) : sz d (grow d a) = sz d a+1 := by
  have v' := valid_grow.mpr v
  unfold sz
  cases d
  · rw [length_one _ v',length_one a v]
    unfold grow
    split <;> dsimp only <;> omega
  · rw [length_two,length_two]
    simp only [grow,true_or,if_true]
    omega

theorem grow_weight (v : Valid d a) : wt d (grow d a) = wt d a := by
  unfold wt
  cases d
  · rw [choices_one _ (valid_grow.mpr v),choices_one _ v]
    by_cases h : a.q = 0
    · simp [grow,h]
    · have hp := (v rfl).2.2.resolve_right h
      simp [grow,h,hp]
  · rw [choices_two,choices_two]
    rfl

theorem grow_model : grow d a ∈ models (n+1) d ↔ a ∈ models n d := by
  rw [model_mem,model_mem,valid_grow]
  exact and_congr_right fun v => by rw [grow_size v,Nat.succ.injEq]

theorem selected (d : Bool) (n : ℕ) (P : Shape → Prop) [DecidablePred P] :
    byShape d n P = ∑ a ∈ (models n d).filter P, wt d a := by
  unfold byShape
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp

/-- E counts choices whose unshared diagonal has even size. -/
noncomputable def freeCount (d : Bool) (n : ℕ) := byShape d n (fun a => free d a%2 = 0)

theorem grow_count (n : ℕ) (d : Bool) :
    freeCount d n = byShape d (n+1) (fun a => free d a%2 = 1) := by
  rw [freeCount,selected,selected]
  apply sum_bij' (fun a _ => grow d a) (fun a _ => shrink d a)
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨grow_model.mpr hm,by rw [free_grow]; omega⟩
  · intro a ha
    obtain ⟨hm,he⟩ := mem_filter.mp ha
    have h := grow_shrink (d := d) (a := a) (by omega)
    have hh := free_grow d (shrink d a)
    rw [h] at hh
    exact mem_filter.mpr ⟨grow_model.mp (by rw [h]; exact hm),by omega⟩
  · exact fun a _ => shrink_grow d a
  · intro a ha
    have h := (mem_filter.mp ha).2
    exact grow_shrink (by omega)
  · exact fun _ ha => (grow_weight (model_mem.mp (mem_filter.mp ha).1).1).symm

theorem free_step (n : ℕ) (d : Bool) :
    freeCount d (n+1) + freeCount d n = classCount (n+1) (count d) := by
  rw [grow_count n d,freeCount,selected,selected,sum_filter,sum_filter,← sum_add_distrib,← weight_all]
  refine sum_congr rfl fun a _ => ?_
  split_ifs <;> omega

end IncCycles.Stats
