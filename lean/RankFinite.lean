/-
A terminating decision procedure for finitely many required and forbidden
transitive translations. The test is valid in every positive dimension.
-/
import RankImplication
import Mathlib.Data.Fintype.Pi

set_option autoImplicit false
namespace LatticeTransitivity
open Finset

variable {d p : ℕ}

/-- A row vector over the residues modulo p defines an additive character. -/
def linear (c : Fin (d+1) → Fin p) : Lattice d →+ ZMod p where
  toFun z := ∑ i, (z i : ZMod p) * (c i : ℕ)
  map_zero' := by simp
  map_add' z t := by simp [add_mul,Finset.sum_add_distrib]

theorem linear_all [NeZero p] (θ : Lattice d →+ ZMod p) :
    ∃ c : Fin (d+1) → Fin p, linear c = θ := by
  let e (i : Fin (d+1)) : Lattice d := Pi.single i 1
  let c (i : Fin (d+1)) : Fin p := ⟨(θ (e i)).val,ZMod.val_lt _⟩
  refine ⟨c, AddMonoidHom.ext fun z => ?_⟩
  have hz : z = ∑ i, z i • e i := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,e,Pi.single_apply]
    simp
  change ∑ i, (z i : ZMod p) * (c i : ℕ) = θ z
  calc
    _ = ∑ i, θ (z i • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul,zsmul_eq_mul]
      simp [c]
    _ = _ := by rw [← map_sum,← hz]

/-- Bound the prime tests by the largest coordinate magnitude. -/
def height (v : Lattice d) := Finset.univ.sup fun i => (v i).natAbs

theorem CommonDivisor.le_height {v : Lattice d} (hv : v ≠ 0)
    (h : CommonDivisor p v) : p ≤ height v := by
  obtain ⟨i,hi⟩ := dual_nonzero hv
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hi) (Int.natCast_dvd.mp (h i))).trans
    (le_sup (f:=fun i => (v i).natAbs) (mem_univ i))

instance (p : ℕ) (v : Lattice d) : Decidable (CommonDivisor p v) := by
  unfold CommonDivisor
  infer_instance

/-- Enumerate a finite set of possible separating characters. -/
def covers (s : Finset (Lattice d)) (p : ℕ) : Bool :=
  decide (∀ c : Fin (d+1) → Fin p, ∃ w ∈ s, linear c w = 0)

theorem covers_iff (s : Finset (Lattice d)) (hp : p.Prime) :
    covers s p = true ↔ ∀ θ : Lattice d →+ ZMod p, ∃ w ∈ s, θ w = 0 := by
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [covers,decide_eq_true_eq]
  refine ⟨fun h θ => ?_,fun h c => h (linear c)⟩
  obtain ⟨c,rfl⟩ := linear_all θ
  exact h c

def primeTests (s : Finset (Lattice d)) (v : Lattice d) : Prop :=
  ∀ p ∈ Finset.range (height v + 1), Nat.Prime p → CommonDivisor p v → covers s p = true

instance (s : Finset (Lattice d)) (v : Lattice d) : Decidable (primeTests s v) := by
  unfold primeTests
  infer_instance

/-- Test whether the required vectors force one more vector. -/
def implies (s : Finset (Lattice d)) (v : Lattice d) : Bool :=
  decide (0 ∈ s ∨ (v ≠ 0 ∧ (∃ w ∈ s, det v w = 0) ∧
    primeTests s v))

theorem implies_iff (s : Finset (Lattice d)) (v : Lattice d) :
    implies s v = true ↔ v ∈ forced (s : Set (Lattice d)) := by
  rw [implies,decide_eq_true_eq]
  simp only [primeTests,forced_iff,Finset.mem_coe]
  apply or_congr Iff.rfl
  refine and_congr_right fun hv => and_congr_right fun _ => ?_
  constructor
  · intro h p hp hc
    exact (covers_iff s hp).mp
      (h p (mem_range.mpr (Nat.lt_succ_of_le (hc.le_height hv))) hp hc)
  · intro h p _ hp hc
    exact (covers_iff s hp).mpr (h p hp hc)

/-- A finite list of constraints is compatible if a single subshift realizes it. -/
def compatible (s t : Finset (Lattice d)) : Bool :=
  decide (∀ z ∈ t, implies s z ≠ true)

/-- Correctness includes the realization of *all* negative answers at once. -/
theorem compatible_iff (s t : Finset (Lattice d)) :
    compatible s t = true ↔
    ∃ X : Set (Config d Bool), Subshift X ∧ (s : Set (Lattice d)) ⊆ spectrum X ∧
      ∀ v ∈ t, v ∉ spectrum X := by
  rw [compatible,decide_eq_true_eq]
  simpa only [ne_eq,implies_iff,Finset.mem_coe] using
    (simultaneous (s : Set (Lattice d)) (t : Set (Lattice d))).symm

/-- The canonical realizable enlargement is the intersection of all the
solutions, even when both sets in the decision problem are infinite. -/
theorem forced_minimum (S : Set (Lattice d)) :
    IsLeast {T | Realizable T ∧ S ⊆ T} (forced S) :=
  ⟨⟨forced_realizable S,subset_forced S⟩,fun T h _ hv => hv T h.1 h.2⟩

end LatticeTransitivity
