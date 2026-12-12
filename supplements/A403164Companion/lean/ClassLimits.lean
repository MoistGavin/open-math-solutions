import RatioLimits

/-! Normalized class counts on even and odd subsequences. -/
namespace IncCycles.Rates
open Filter Topology

noncomputable def E (f : ℕ → ℕ) (m : ℕ) : ℝ := f (2*m) / b m
noncomputable def O (f : ℕ → ℕ) (m : ℕ) : ℝ := f (2*m+1) / b m
noncomputable def delta (f : ℕ → ℕ) (m : ℕ) := O f m - E f m
noncomputable def U (f : ℕ → ℕ) (m : ℕ) := (diff f (2*m) : ℝ) / b (m+1)
noncomputable def V (f : ℕ → ℕ) (m : ℕ) := (diff f (2*m+1) : ℝ) / b (m+1)

theorem delta_step (f : ℕ → ℕ) (m : ℕ) :
    delta f (m+1) = rho m*delta f m + (U f m + V f m) := by
  unfold delta E O rho U V diff
  rw [show 2*(m+1)=2*m+2 by omega,show 2*m+1+2=2*m+2+1 by omega]
  push_cast
  have h := (b_pos m).ne'
  have k := (b_pos (m+1)).ne'
  field_simp
  ring

theorem even_rec (f : ℕ → ℕ) (m : ℕ) :
    E f (m+1) = rho m*E f m + (2*rho m*delta f m + U f m) := by
  unfold delta E O rho U diff
  rw [show 2*(m+1)=2*m+2 by omega]
  push_cast
  have h := (b_pos m).ne'
  have k := (b_pos (m+1)).ne'
  field_simp
  ring

/-- Transfer the limits of the normalized second differences. -/
theorem limits {f : ℕ → ℕ} {u v : ℝ} (hu : Tendsto (U f) atTop (𝓝 u))
    (hv : Tendsto (V f) atTop (𝓝 v)) :
    Tendsto (E f) atTop (𝓝 ((20*u+8*v)/9)) ∧
    Tendsto (O f) atTop (𝓝 ((32*u+20*v)/9)) := by
  have h := stable (delta_step f) (hu.add hv)
  have e := stable (even_rec f) (((rho_lim.const_mul 2).mul h).add hu)
  rw [show 4*(2*(1/4)*(4*(u+v)/3)+u)/3=(20*u+8*v)/9 by ring] at e
  refine ⟨e,?_⟩
  have o := h.add e
  rw [show 4*(u+v)/3+(20*u+8*v)/9=(32*u+20*v)/9 by ring] at o
  exact o.congr (fun n => sub_add_cancel _ _)

theorem bin_real (n : ℕ) : (bin n : ℝ) = b n := by simp [bin,b]

theorem u_one {m : ℕ} (h : 0 < m) :
    U f₁ m = rho m*(1-2*(1/((m:ℝ)+1))) := by
  have e : b m = ((m:ℝ)+1)*catalan m := by
    rw [← bin_real,bin_cat]
    push_cast
    rfl
  have k : (m:ℝ)+1 ≠ 0 := by positivity
  have ne := (b_pos (m+1)).ne'
  rw [U,(even_step m h).2.1,rho,e]
  push_cast
  field_simp
  ring

theorem u_two {m : ℕ} (h : 0 < m) : U f₂ m = U f₁ m / 2 := by
  have hh : 2*diff f₂ (2*m) = diff f₁ (2*m) :=
    (even_step m h).2.2.trans (even_step m h).2.1.symm
  unfold U
  rw [← hh]
  push_cast
  ring

theorem v_one (m : ℕ) : V f₁ m = 1/2 := by
  have hh : 2*(diff f₁ (2*m+1) : ℝ) = b (m+1) := by
    rw [← bin_real]
    exact_mod_cast (odd_step m).2.1
  rw [V,div_eq_div_iff (b_pos _).ne' (by norm_num),one_mul,mul_comm,hh]

theorem v_two (m : ℕ) : V f₂ m = 0 := by rw [V,(odd_step m).2.2]; simp

theorem u_one_lim : Tendsto (U f₁) atTop (𝓝 (1/4)) := by
  have h := rho_lim.mul ((tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2))
  rw [mul_zero,sub_zero,mul_one] at h
  exact h.congr' (eventually_atTop.mpr ⟨1,fun _ hn => (u_one hn).symm⟩)

theorem u_two_lim : Tendsto (U f₂) atTop (𝓝 (1/8)) := by
  have h := u_one_lim.div_const 2
  rw [show (1:ℝ)/4/2=1/8 by norm_num] at h
  exact h.congr' (eventually_atTop.mpr ⟨1,fun _ hn => (u_two hn).symm⟩)

theorem one_limits : Tendsto (E f₁) atTop (𝓝 1) ∧ Tendsto (O f₁) atTop (𝓝 2) := by
  have h := limits u_one_lim (show Tendsto (V f₁) atTop (𝓝 (1/2)) from
    tendsto_const_nhds.congr fun n => (v_one n).symm)
  norm_num at h
  exact h

theorem two_limits :
    Tendsto (E f₂) atTop (𝓝 (5/18)) ∧ Tendsto (O f₂) atTop (𝓝 (4/9)) := by
  have h := limits u_two_lim (show Tendsto (V f₂) atTop (𝓝 0) from
    tendsto_const_nhds.congr fun n => (v_two n).symm)
  norm_num at h ⊢
  exact h

end IncCycles.Rates
