/-
Visibility in the Eisenstein basis. No lattice point lies in the
open segment precisely when the coordinate difference is primitive.
-/
import SpiralLimit

set_option autoImplicit false
namespace EisensteinSpiral
open Finset Filter
open scoped Topology Real

/-- Coordinates in the basis 1,ω, where ω = exp(2πi/3). The program
uses the basis 1,1+ω, so the first coordinate changes by the second. -/
def eisenstein (n : ℕ) : Point := ((point n).1+(point n).2,(point n).2)

@[simp] theorem eisenstein_zero : eisenstein 0 = (0,0) := by simp [eisenstein]

theorem ring_start (r : ℕ) : eisenstein (last r + 1) = (1,-(r:ℤ)) := by
  have h := point_block r 0 (by omega)
  rw [Nat.add_zero] at h
  simp [eisenstein,h,edge]

theorem gap_coords (n m : ℕ) : gap (eisenstein n) (eisenstein m) = gap (point n) (point m) := by
  simp only [gap,eisenstein]
  rw [show (point n).1+(point n).2 - ((point m).1+(point m).2) =
    ((point n).1-(point m).1)+((point n).2-(point m).2) by ring,Int.gcd_add_self_left]

/-- Distinct endpoints p and q, with no lattice point in the open segment
q + t(p-q). Affine interpolation is componentwise in a lattice basis. -/
def Visible (p q : Point) : Prop :=
  p ≠ q ∧ ¬∃ (z : Point) (t : ℝ), 0 < t ∧ t < 1 ∧
    (z.1 : ℝ)-q.1 = t*((p.1 : ℝ)-q.1) ∧ (z.2 : ℝ)-q.2 = t*((p.2 : ℝ)-q.2)

theorem visible_iff (p q : Point) : Visible p q ↔ gap p q = 1 := by
  let x := p.1-q.1
  let y := p.2-q.2
  let g := Int.gcd x y
  change Visible p q ↔ g = 1
  constructor
  · rintro ⟨hne,hinter⟩
    have h₀ : 0 < g := by
      rw [Nat.pos_iff_ne_zero,ne_eq,Int.gcd_eq_zero_iff]
      exact fun h => hne (Prod.ext (sub_eq_zero.mp h.1) (sub_eq_zero.mp h.2))
    by_contra e
    have hg : (1:ℝ) < g := by exact_mod_cast (show 1 < g by omega)
    have hg₀ : (0:ℝ) < g := by linarith
    obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
    obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
    have h₁ : (p.1:ℝ) - q.1 = (g:ℝ)*a := by exact_mod_cast ha
    have h₂ : (p.2:ℝ) - q.2 = (g:ℝ)*b := by exact_mod_cast hb
    apply hinter
    refine ⟨(q.1+a,q.2+b),1/(g:ℝ),by positivity,(div_lt_one hg₀).mpr hg,?_,?_⟩
    · push_cast
      rw [h₁]
      field_simp; ring
    · push_cast
      rw [h₂]
      field_simp; ring
  · intro e
    constructor
    · rintro rfl
      change gap p p = 1 at e
      simp [gap] at e
    · rintro ⟨z,t,ht,ht',h₁,h₂⟩
      let A := Int.gcdA x y
      let B := Int.gcdB x y
      have hb : x*A + y*B = 1 := by
        rw [← Int.gcd_eq_gcd_ab]
        exact_mod_cast e
      have hb' : ((p.1:ℝ)-q.1)*A + ((p.2:ℝ)-q.2)*B = 1 := by exact_mod_cast hb
      let C := (z.1-q.1)*A + (z.2-q.2)*B
      have hc : (C:ℝ) = t := by
        unfold C
        push_cast
        rw [h₁,h₂, mul_assoc,mul_assoc,← mul_add,hb',mul_one]
      have lo : 0 < C := by exact_mod_cast (show (0:ℝ) < C by linarith)
      have hi : C < 1 := by exact_mod_cast (show (C:ℝ) < 1 by linarith)
      omega

open scoped Classical in
noncomputable def visibleCount (n : ℕ) :=
  #((range n).filter fun m => Visible (eisenstein n) (eisenstein m))

theorem visible_count (n : ℕ) : visibleCount n = count n := by
  unfold visibleCount count
  congr 1
  ext m
  simp only [mem_filter,visible_iff,gap_coords]

theorem visible_formula (n : ℕ) :
    (visibleCount n : ℤ) = ∑ d ∈ Icc 1 (2*level n),
      ArithmeticFunction.moebius d * (residueCount d n : ℤ) := by
  rw [visible_count,exact_formula]

theorem visible_discrepancy (n : ℕ) :
    |(visibleCount n : ℝ) - n*(6/π^2)| ≤
      (level n:ℝ) * (47 + 18 * Real.log (2*(level n:ℝ))) := by
  rw [visible_count]
  exact discrepancy n

/-- The conjectured limit for earlier lattice points with an open line
of sight from the nth point of the Eisenstein hexagonal spiral. -/
theorem a401675_visible :
    Tendsto (fun n : ℕ => (visibleCount n:ℝ)/n) atTop (𝓝 (6/π^2)) := by
  simp only [visible_count]
  exact a401675

end EisensteinSpiral
