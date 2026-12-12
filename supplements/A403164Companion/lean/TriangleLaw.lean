import ClassLimits

/-! A parity-dependent limiting law for the number of 3-cycles in
a uniformly sampled permutation of A403164. -/
namespace IncCycles.Rates
open Filter Topology

theorem even_zero (m : ℕ) : E f₀ m = 1 := by
  rw [E,f₀,class_zero,show 2*m/2=m by omega]
  exact div_self (b_pos m).ne'

theorem odd_zero (m : ℕ) : O f₀ m = 1 / (2*rho m) := by
  have e : 2 * f₀ (2*m+1) = Nat.centralBinom (m+1) := by
    rw [f₀,class_zero,show (2*m+1)/2=m by omega,Nat.centralBinom_eq_two_mul_choose,
      show 2*(m+1)=2*m+1+1 by omega,Nat.choose_succ_succ',
      Nat.choose_symm_of_eq_add (show 2*m+1=m+(m+1) by omega),two_mul]
  have he : 2*(f₀ (2*m+1) : ℝ) = b (m+1) := by unfold b; exact_mod_cast e
  have hb := (b_pos m).ne'
  have hc := (b_pos (m+1)).ne'
  rw [O,rho]
  field_simp
  linarith only [he]

theorem zero_limits : Tendsto (E f₀) atTop (𝓝 1) ∧ Tendsto (O f₀) atTop (𝓝 2) := by
  refine ⟨tendsto_const_nhds.congr (fun n => (even_zero n).symm),?_⟩
  have h := (tendsto_const_nhds (x := (1:ℝ))).div (rho_lim.const_mul 2) (by norm_num)
  rw [show (1:ℝ)/(2*(1/4))=2 by norm_num] at h
  exact h.congr fun n => (odd_zero n).symm

theorem count_split (n : ℕ) : oeisCount n = f₀ n + f₁ n + f₂ n := by
  rw [oeisCount_eq,class_sum]
  rfl

theorem count_pos (n : ℕ) : 0 < oeisCount n := by
  rw [count_split,f₀,class_zero]
  have := Nat.choose_pos (Nat.div_le_self n 2)
  omega

theorem total_limits :
    Tendsto (E oeisCount) atTop (𝓝 (41/18)) ∧ Tendsto (O oeisCount) atTop (𝓝 (40/9)) := by
  have h := (zero_limits.1.add one_limits.1).add two_limits.1
  have k := (zero_limits.2.add one_limits.2).add two_limits.2
  rw [show (1:ℝ)+1+5/18=41/18 by norm_num] at h
  rw [show (2:ℝ)+2+4/9=40/9 by norm_num] at k
  constructor
  · refine h.congr fun n => ?_
    simp only [E,count_split,Nat.cast_add,add_div]
  · refine k.congr fun n => ?_
    simp only [O,count_split,Nat.cast_add,add_div]

/-- Probability of exactly j increasing 3-cycles among the indicated permutations. -/
noncomputable def prob (j n : ℕ) := (classCount n j : ℝ)/oeisCount n

theorem impossible {j : ℕ} (h : 2 < j) (n : ℕ) : prob j n = 0 := by
  simp [prob,class_large n j h]

private theorem transfer {f : ℕ → ℕ} {j : ℕ} (h : ∀ n, f n = classCount n j)
    {e o : ℝ} (a : Tendsto (E f) atTop (𝓝 e) ∧ Tendsto (O f) atTop (𝓝 o)) :
    Tendsto (fun n => prob j (2*n)) atTop (𝓝 (e/(41/18))) ∧
    Tendsto (fun n => prob j (2*n+1)) atTop (𝓝 (o/(40/9))) := by
  constructor
  · refine (a.1.div total_limits.1 (by norm_num)).congr (fun n => ?_)
    rw [Pi.div_apply,E,E,h,div_div_div_cancel_right₀ (b_pos n).ne']
    rfl
  · refine (a.2.div total_limits.2 (by norm_num)).congr (fun n => ?_)
    rw [Pi.div_apply,O,O,h,div_div_div_cancel_right₀ (b_pos n).ne']
    rfl

/-- For even sizes the limiting proportions are 18 : 18 : 5.
For odd sizes the limiting proportions are 9 : 9 : 2. -/
theorem triangle_law :
    (Tendsto (fun n => prob 0 (2*n)) atTop (𝓝 (18/41)) ∧
     Tendsto (fun n => prob 0 (2*n+1)) atTop (𝓝 (9/20))) ∧
    (Tendsto (fun n => prob 1 (2*n)) atTop (𝓝 (18/41)) ∧
     Tendsto (fun n => prob 1 (2*n+1)) atTop (𝓝 (9/20))) ∧
    (Tendsto (fun n => prob 2 (2*n)) atTop (𝓝 (5/41)) ∧
     Tendsto (fun n => prob 2 (2*n+1)) atTop (𝓝 (1/10))) := by
  have x := transfer (j := 0) (fun _ => rfl) zero_limits
  have y := transfer (j := 1) (fun _ => rfl) one_limits
  have z := transfer (j := 2) (fun _ => rfl) two_limits
  norm_num at x y z ⊢
  exact ⟨x,y,z⟩

end IncCycles.Rates
