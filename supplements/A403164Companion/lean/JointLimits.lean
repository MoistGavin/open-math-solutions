import FreeLimits

/-! The complete limiting joint law, separated by parity of size. -/
namespace IncCycles.Stats
open Rates Placement Filter Topology

noncomputable def cell (j k n : ℕ) := joint n j k
noncomputable def frequency (j k n : ℕ) := (joint n j k : ℝ) / oeisCount n

theorem zero_pair :
    Tendsto (E (cell 0 0)) atTop (𝓝 (1/2)) ∧ Tendsto (E (cell 0 2)) atTop (𝓝 (1/2)) := by
  have h : Tendsto (E (cell 0 0)) atTop (𝓝 (1/2)) := by
    refine (zero_limits.1.div_const 2).congr' (eventually_atTop.mpr ⟨1,fun m hm => ?_⟩)
    simp only [E,f₀,cell,← zero_even hm,Nat.cast_mul,Nat.cast_ofNat]
    ring
  refine ⟨h,h.congr' (eventually_atTop.mpr ⟨1,fun m hm => ?_⟩)⟩
  simp only [E,cell,zero_even_tie hm]

theorem one_pair :
    Tendsto (O (cell 1 0)) atTop (𝓝 (4/3)) ∧ Tendsto (O (cell 1 2)) atTop (𝓝 (2/3)) := by
  have h (m : ℕ) : cell 1 0 (2*m+1) = freeCount false (2*m+1) ∧
      cell 1 0 (2*m+1) + cell 1 2 (2*m+1) = f₁ (2*m+1) :=
    joint_same _ false (by change (2*m+1)%2 = 1%2; omega)
  have a : Tendsto (O (cell 1 0)) atTop (𝓝 (4/3)) :=
    one_free.congr fun m => by rw [O,O,(h m).1]
  have b := one_limits.2.sub a
  rw [show (2:ℝ)-4/3=2/3 by norm_num] at b
  refine ⟨a,b.congr fun m => ?_⟩
  rw [O,O,O,← (h m).2,Nat.cast_add,add_div,add_sub_cancel_left]

theorem two_pair :
    Tendsto (E (cell 2 0)) atTop (𝓝 (2/9)) ∧ Tendsto (E (cell 2 2)) atTop (𝓝 (1/18)) := by
  have h (m : ℕ) : cell 2 0 (2*m) = freeCount true (2*m) ∧
      cell 2 0 (2*m) + cell 2 2 (2*m) = f₂ (2*m) :=
    joint_same _ true (by change (2*m)%2 = 2%2; omega)
  have a : Tendsto (E (cell 2 0)) atTop (𝓝 (2/9)) :=
    two_free.congr fun m => by rw [E,E,(h m).1]
  have b := two_limits.1.sub a
  rw [show (5:ℝ)/18-2/9=1/18 by norm_num] at b
  refine ⟨a,b.congr fun m => ?_⟩
  rw [E,E,E,← (h m).2,Nat.cast_add,add_div,add_sub_cancel_left]

theorem single_fixed :
    Tendsto (O (cell 0 1)) atTop (𝓝 2) ∧ Tendsto (E (cell 1 1)) atTop (𝓝 1) ∧
    Tendsto (O (cell 2 1)) atTop (𝓝 (4/9)) := by
  refine ⟨zero_limits.2.congr fun m => ?_,one_limits.1.congr fun m => ?_,
    two_limits.2.congr fun m => ?_⟩
  · rw [O,O,cell,zero_odd,f₀]
  · have h : cell 1 1 (2*m) = f₁ (2*m) :=
      joint_opposite _ false (by change (2*m)%2 ≠ 1%2; omega)
    rw [E,E,h]
  · have h : cell 2 1 (2*m+1) = f₂ (2*m+1) :=
      joint_opposite _ true (by change (2*m+1)%2 ≠ 2%2; omega)
    rw [O,O,h]

private theorem prob_even {j k : ℕ} {x : ℝ} (h : Tendsto (E (cell j k)) atTop (𝓝 x)) :
    Tendsto (fun n => frequency j k (2*n)) atTop (𝓝 (x/(41/18))) := by
  refine (h.div total_limits.1 (by norm_num)).congr fun n => ?_
  rw [Pi.div_apply,E,E,div_div_div_cancel_right₀ (b_pos n).ne']
  rfl

private theorem prob_odd {j k : ℕ} {x : ℝ} (h : Tendsto (O (cell j k)) atTop (𝓝 x)) :
    Tendsto (fun n => frequency j k (2*n+1)) atTop (𝓝 (x/(40/9))) := by
  refine (h.div total_limits.2 (by norm_num)).congr fun n => ?_
  rw [Pi.div_apply,O,O,div_div_div_cancel_right₀ (b_pos n).ne']
  rfl

theorem even_law :
    Tendsto (fun n => frequency 0 0 (2*n)) atTop (𝓝 (9/41)) ∧
    Tendsto (fun n => frequency 0 2 (2*n)) atTop (𝓝 (9/41)) ∧
    Tendsto (fun n => frequency 1 1 (2*n)) atTop (𝓝 (18/41)) ∧
    Tendsto (fun n => frequency 2 0 (2*n)) atTop (𝓝 (4/41)) ∧
    Tendsto (fun n => frequency 2 2 (2*n)) atTop (𝓝 (1/41)) := by
  have a := prob_even zero_pair.1
  have b := prob_even zero_pair.2
  have c := prob_even single_fixed.2.1
  have d := prob_even two_pair.1
  have e := prob_even two_pair.2
  norm_num at a b c d e ⊢
  exact ⟨a,b,c,d,e⟩

theorem odd_law :
    Tendsto (fun n => frequency 0 1 (2*n+1)) atTop (𝓝 (9/20)) ∧
    Tendsto (fun n => frequency 1 0 (2*n+1)) atTop (𝓝 (3/10)) ∧
    Tendsto (fun n => frequency 1 2 (2*n+1)) atTop (𝓝 (3/20)) ∧
    Tendsto (fun n => frequency 2 1 (2*n+1)) atTop (𝓝 (1/10)) := by
  have a := prob_odd single_fixed.1
  have b := prob_odd one_pair.1
  have c := prob_odd one_pair.2
  have d := prob_odd single_fixed.2.2
  norm_num at a b c d ⊢
  exact ⟨a,b,c,d⟩

end IncCycles.Stats
