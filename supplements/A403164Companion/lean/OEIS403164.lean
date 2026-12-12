import A403164
import CycleReading
import Mathlib.RingTheory.Localization.FractionRing

/-!
The literal OEIS generating function. We divide in the fraction field of
the integral formal power series ring. Its left side is in the image of that
ring, so the apparent pole at the origin is removable.
-/
namespace IncCycles
open PowerSeries Series

noncomputable def oeisSeries : PS := PowerSeries.mk fun n => (oeisCount n : ℤ)

open scoped Classical

theorem oeis_coeff (n : ℕ) : coeff n oeisSeries =
    (Fintype.card {σ : Equiv.Perm (Fin n) // Avoids σ ∧ IncreasingCycles σ} : ℤ) := by
  rw [oeisSeries,coeff_mk]
  rfl

theorem cleared :
    2*X*(1-X)^2*D*oeisSeries = 1+3*X-2*X^2-7*X^3-(1+X+2*X^2-3*X^3)*D := by
  simp only [oeisSeries,oeisCount_eq]
  exact A403164

/-- Embed integral power series without changing their coefficients. -/
noncomputable def embed := algebraMap PS (FractionRing PS)

theorem embed_injective : Function.Injective embed :=
  IsFractionRing.injective PS (FractionRing PS)

/-- The square root is characterized by its square and constant term.
The formula holds for any series satisfying those two equations. -/
theorem literal (r : PS) (hr : constantCoeff r = 1) (hs : r^2 = 1-4*X^2) :
    let x := embed X
    embed oeisSeries =
      ((1+3*x-2*x^2-7*x^3)/embed r-(1+x+2*x^2-3*x^3))/(2*x*(1-x)^2) := by
  obtain rfl := root_unique hr hs
  dsimp only
  have h := (map_ne_zero_iff embed embed_injective).mpr denominator_ne
  simp only [map_mul,map_sub,map_ofNat,map_one,map_pow] at h
  have hm := left_ne_zero_of_mul h
  have hd := right_ne_zero_of_mul h
  rw [eq_div_iff hm,eq_sub_iff_add_eq,eq_div_iff hd]
  have e := congrArg embed cleared
  simp only [map_mul,map_add,map_sub,map_ofNat,map_one,map_pow] at e
  rw [eq_sub_iff_add_eq] at e
  rw [← e]
  ring

/-- All ingredients together, with no hypotheses or selected branch left implicit. -/
theorem OEIS_A403164 :
    (∀ n, coeff n oeisSeries = (oeisCount n : ℤ)) ∧
    constantCoeff D = 1 ∧ D^2 = 1-4*X^2 ∧
    (let x := embed X
     embed oeisSeries =
       ((1+3*x-2*x^2-7*x^3)/embed D-(1+x+2*x^2-3*x^3))/(2*x*(1-x)^2)) :=
  ⟨fun n => oeis_coeff n,D_zero,D_square,literal D D_zero D_square⟩

end IncCycles
