import PlacementCounts
import AssemblySeries

/-!
A403164 from finite permutations to the conjectured generating function.
The statement is integral, with denominators cleared. The two equations
and the constant term characterize both the series and the square root.
-/
namespace IncCycles
open PowerSeries Series

theorem class_one_series : A 1 = oneSeries := by
  ext n
  rw [A_coeff,one_coeff,Placement.class_one]

theorem class_two_series : A 2 = twoSeries := by
  ext n
  rw [A_coeff,two_coeff,Placement.class_two]

/-- The variable u marks the number of increasing triangles. -/
theorem refined (u : PS) :
    PowerSeries.mk (fun n => (classCount n 0 : ℤ)) + u*A 1 + u^2*A 2 =
      B + X*(2*B-c) + u*(X^3*c*g^2*(1+v)*Series.seq v) +
        u^2*(X^6*c^3*g^2*B) := by
  have h : Series.seq (t+t) = B :=
    seq_eq (by simp [t_zero]) (by rw [← two_mul]; exact B_cancel)
  rw [class_one_series,class_two_series,twoSeries,h,← zero_series]
  rfl

/-- The conjectured expression, with all denominators cleared. -/
theorem A403164 :
    2*X*(1-X)^2*D*PowerSeries.mk (fun n => (total n : ℤ)) =
      1+3*X-2*X^2-7*X^3-(1+X+2*X^2-3*X^3)*D :=
  from_placements Placement.class_one Placement.class_two

theorem root_unique {r : PS} (h₀ : constantCoeff r = 1) (h : r^2 = 1-4*X^2) : r = D := by
  have ne : r+D ≠ 0 := by
    intro e
    have q := congrArg constantCoeff e
    rw [map_add,h₀,D_zero,map_zero] at q
    contradiction
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp _).resolve_right ne
  rw [mul_comm,← sq_sub_sq,h,D_square,sub_self]

theorem denominator_ne : (2*X*(1-X)^2*D : PS) ≠ 0 := by
  have hd : D ≠ 0 := fun h => by simpa [h] using D_zero
  have he : (1-X : PS) ≠ 0 := by
    intro h
    have q := congrArg constantCoeff h
    simp at q
  have h2 : (2 : PS) ≠ 0 := by
    intro h
    have q := congrArg constantCoeff h
    rw [map_ofNat,map_zero] at q
    contradiction
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 PowerSeries.X_ne_zero)
    (pow_ne_zero _ he)) hd

/-- Exact uniqueness of the OEIS series and of the normalized root. -/
theorem characterization (f r : PS) :
    (constantCoeff r = 1 ∧ r^2 = 1-4*X^2 ∧
      2*X*(1-X)^2*r*f = 1+3*X-2*X^2-7*X^3-(1+X+2*X^2-3*X^3)*r) ↔
    (r = D ∧ f = PowerSeries.mk (fun n => (total n : ℤ))) := by
  constructor
  · rintro ⟨h₀,h,e⟩
    have hr := root_unique h₀ h
    subst r
    exact ⟨rfl,mul_left_cancel₀ denominator_ne (e.trans A403164.symm)⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨D_zero,D_square,A403164⟩

end IncCycles
