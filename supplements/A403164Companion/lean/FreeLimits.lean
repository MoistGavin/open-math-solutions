import JointCounts

/-! Normalization of the even-diagonal count. -/
namespace IncCycles.Stats
open Rates Placement Filter Topology

noncomputable def family (d : Bool) (n : ℕ) := classCount n (count d)

theorem even_free (d : Bool) (m : ℕ) :
    E (freeCount d) (m+1) = E (family d) (m+1) - rho m * O (freeCount d) m := by
  have h : (freeCount d (2*m+1+1) : ℝ) + freeCount d (2*m+1) =
      family d (2*m+1+1) := by
    unfold family
    exact_mod_cast free_step (2*m+1) d
  have k := (b_pos m).ne'
  have l := (b_pos (m+1)).ne'
  unfold E O rho
  rw [show 2*(m+1)=2*m+1+1 by omega,← h]
  field_simp
  ring

theorem odd_free (d : Bool) (m : ℕ) :
    O (freeCount d) (m+1) = rho m * O (freeCount d) m + delta (family d) (m+1) := by
  have h : O (freeCount d) (m+1) + E (freeCount d) (m+1) = O (family d) (m+1) := by
    unfold E O family
    rw [← add_div,← Nat.cast_add,free_step]
  rw [even_free] at h
  unfold delta
  linarith only [h]

theorem free_limits (d : Bool) {e o : ℝ}
    (h : Tendsto (E (family d)) atTop (𝓝 e) ∧ Tendsto (O (family d)) atTop (𝓝 o)) :
    Tendsto (E (freeCount d)) atTop (𝓝 (e-(o-e)/3)) ∧
    Tendsto (O (freeCount d)) atTop (𝓝 (4*(o-e)/3)) := by
  have hd : Tendsto (fun n => delta (family d) (n+1)) atTop (𝓝 (o-e)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (h.2.sub h.1)
  have ho := stable (odd_free d) hd
  refine ⟨(tendsto_add_atTop_iff_nat 1).mp ?_,ho⟩
  have he := ((tendsto_add_atTop_iff_nat 1).mpr h.1).sub (rho_lim.mul ho)
  rw [show e-1/4*(4*(o-e)/3) = e-(o-e)/3 by ring] at he
  exact he.congr fun n => (even_free d n).symm

theorem one_free :
    Tendsto (O (freeCount false)) atTop (𝓝 (4/3)) := by
  have h := (free_limits false one_limits).2
  norm_num at h ⊢
  exact h

theorem two_free :
    Tendsto (E (freeCount true)) atTop (𝓝 (2/9)) := by
  have h := (free_limits true two_limits).1
  norm_num at h ⊢
  exact h

end IncCycles.Stats
