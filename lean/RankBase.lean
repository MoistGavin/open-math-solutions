import Mathlib.Topology.Constructions
import Mathlib.Logic.Encodable.Pi
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Set.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Transitive translations of subshifts in arbitrary positive rank

The multidimensional question of MathOverflow 512635, under precisely its proposed
definition, generalized to finite-dimensional lattices. A positive iterate of the translation by `v` translates
by `n • v`. We use ambient opens intersecting the subshift, equivalently nonempty
opens in its relative topology. The algebraic characterization is `SpectrumForm`.
-/

namespace LatticeTransitivity

open Set

variable {d : ℕ}

abbrev Lattice (d : ℕ) := Fin (d + 1) → ℤ
abbrev Config (d : ℕ) (A : Type) := (Lattice d) → A
abbrev Family (d : ℕ) := ∀ p : ℕ, (Lattice d) →+ ZMod p

variable {A : Type}

def shift (z : Lattice d) (x : Config d A) : Config d A := fun t => x (t + z)

@[simp] theorem shift_zero (x : Config d A) : shift 0 x = x := by
  funext t
  simp [shift]

theorem shift_shift (u v : Lattice d) (x : Config d A) :
    shift u (shift v x) = shift (u + v) x := by
  funext t
  simp [shift, add_assoc]

variable [TopologicalSpace A]

theorem continuous_shift (z : Lattice d) : Continuous (shift (A := A) z) :=
  continuous_pi fun t => continuous_apply (t + z)

structure Subshift (X : Set (Config d A)) : Prop where
  nonempty : X.Nonempty
  closed : IsClosed X
  inv : ∀ z x, x ∈ X → shift z x ∈ X

def Patch (X U : Set (Config d A)) : Prop := IsOpen U ∧ ∃ x ∈ X, x ∈ U

def Hit (X U V : Set (Config d A)) (z : Lattice d) : Prop :=
  ∃ x ∈ X, x ∈ U ∧ shift z x ∈ V

def Trans (X : Set (Config d A)) (v : Lattice d) : Prop :=
  ∀ U V, Patch X U → Patch X V → ∃ n : ℤ, 0 < n ∧ Hit X U V (n • v)

def spectrum (X : Set (Config d A)) : Set (Lattice d) := {v | Trans X v}

/-- All two-by-two minors vanish exactly on rationally parallel pairs. -/
def det (u v : Lattice d) : Fin (d + 1) → Fin (d + 1) → ℤ :=
  fun i j => u i * v j - u j * v i

/-- Exclude zero, the indicated lines, and at most one kernel per prime.
A zero homomorphism disables the corresponding prime. -/
def Allowed (D : Set (Lattice d)) (χ : Family d) (v : Lattice d) : Prop :=
  v ≠ 0 ∧ (∀ u ∈ D, det u v ≠ 0) ∧
    ∀ p : ℕ, p.Prime → χ p ≠ 0 → χ p v ≠ 0

def SpectrumForm (S : Set (Lattice d)) : Prop :=
  S = univ ∨ ∃ D χ, S = {v | Allowed D χ v}

variable {X U V W : Set (Config d A)} {v u w : Lattice d}

theorem Patch.pre (h : Subshift X) (hU : Patch X U) (u : Lattice d) :
    Patch X (shift u ⁻¹' U) := by
  obtain ⟨ho, x, hx, hu⟩ := hU
  refine ⟨ho.preimage (continuous_shift u), shift (-u) x, h.inv _ _ hx, ?_⟩
  simpa [mem_preimage, shift_shift] using hu

theorem Hit.patch (hu : IsOpen U) (hv : IsOpen V) (hw : Hit X U V w) :
    Patch X (U ∩ shift w ⁻¹' V) := by
  obtain ⟨x, hx, hux, hvx⟩ := hw
  exact ⟨hu.inter (hv.preimage (continuous_shift w)), x, hx, hux, hvx⟩

theorem Hit.flip (h : Subshift X) (hu : Hit X U V u) : Hit X V U (-u) := by
  obtain ⟨x, hx, hux, hvx⟩ := hu
  exact ⟨shift u x, h.inv _ _ hx, hvx, by simpa [shift_shift] using hux⟩

omit [TopologicalSpace A] in
theorem Hit.mono {U' V' : Set (Config d A)} (hs : U ⊆ U') (ht : V ⊆ V')
    (hu : Hit X U V u) : Hit X U' V' u := by
  obtain ⟨x, hx, hux, hvx⟩ := hu
  exact ⟨x, hx, hs hux, ht hvx⟩

/-- Every lattice element is congruent to a positive multiple of the transitive
translation modulo one actual return to the prescribed patch. -/
theorem Trans.approx (h : Subshift X) (hv : Trans X v) (hu : Patch X U) (z : Lattice d) :
    ∃ a : ℤ, Hit X U U (a • v - z) := by
  obtain ⟨a, _, x, hx, hux, hax⟩ := hv U _ hu (hu.pre h (-z))
  change shift (-z) (shift (a • v) x) ∈ U at hax
  refine ⟨a, x, hx, hux, ?_⟩
  rwa [shift_shift, add_comm, ← sub_eq_add_neg] at hax

/-- Concatenate two returns, inserting a positive return along a transitive
translation. Both the bridge and the concatenation are returns. -/
theorem Trans.bridge (h : Subshift X) (hv : Trans X v) (ho : IsOpen U)
    (hu : Hit X U U u) (hw : Hit X U U w) :
    ∃ a : ℤ, 0 < a ∧ Hit X U U (a • v) ∧ Hit X U U (u + w + a • v) := by
  obtain ⟨a, ha, x, hx, ⟨hux, hu'⟩, ⟨hax, hw'⟩⟩ :=
    hv _ _ ((hu.flip h).patch ho ho) (hw.patch ho ho)
  refine ⟨a, ha, ⟨x, hx, hux, hax⟩, shift (-u) x, h.inv _ _ hx, hu', ?_⟩
  change shift w (shift (a • v) x) ∈ U at hw'
  rw [shift_shift, show u + w + a • v + -u = w + a • v by abel, ← shift_shift]
  exact hw'

theorem Trans.of_mul (h : Subshift X) {b : ℤ} (hb : b ≠ 0)
    (hv : Trans X (b • v)) : Trans X v := by
  intro U V hu hw
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · obtain ⟨a, ha, hhit⟩ := hv V U hw hu
    refine ⟨-(a * b), neg_pos.mpr (mul_neg_of_pos_of_neg ha hneg), ?_⟩
    rw [neg_smul, mul_smul]
    exact hhit.flip h
  · obtain ⟨a, ha, hhit⟩ := hv U V hu hw
    exact ⟨a * b, mul_pos ha hpos, by rwa [mul_smul]⟩

end LatticeTransitivity
