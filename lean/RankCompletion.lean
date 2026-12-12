/-
A single executable finite-pattern algorithm builds a witness even
when the prescribed positive translations are not themselves realizable.
Its spectrum then consists of exactly their consequences.
-/
import RankWitness
import OracleTest

set_option autoImplicit false
namespace LatticeTransitivity
open Set Oracle

variable {d : ℕ}

/-- No promise on the input set is required. -/
theorem Oracle.completion (f : Input d) : spectrum (output f) = forced (setOfInput f) := by
  by_cases hz : f 0 = true
  · rw [forced_of_zero (show 0 ∈ setOfInput f from hz)]
    rw [output,if_pos hz]
    apply eq_univ_of_forall
    rintro v U V ⟨_, x, (rfl : x = fun _ => false), hu⟩
      ⟨_, y, (rfl : y = fun _ => false), hv⟩
    exact ⟨1,one_pos,fun _ => false,rfl,hu,hv⟩
  rw [output,if_neg hz]
  have sub : setOfInput f ⊆ spectrum (space f) := by
    intro v hv
    exact trans_of_input (fun he => hz (he ▸ hv)) hv
  refine Set.Subset.antisymm ?_
    (fun _ h => h _ ((classification _).mpr (necessary (Oracle.subshift f))) sub)
  intro v hv
  obtain ⟨w,hw,hd⟩ := trans_meets_input hv
  refine force_of_tests (trans_ne_zero hv) (show w ∈ setOfInput f from hw) hd ?_
  rintro p hp ⟨θ,hθ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c,b,hw'⟩ := winner_exists (f:=f) (ψ:=θ) (fun u hu => hθ.2 u hu)
  exact ⟨character d p c,trans_avoids_winner hp hw' hv⟩

/-- Uniform least realization, plus its decision procedure for patterns. -/
theorem uniform_minimum (f : Input d) :
    Subshift (output f) ∧
    IsLeast {T | Realizable T ∧ setOfInput f ⊆ T} (spectrum (output f)) ∧
    ∀ A B, accepts f A B = true ↔ Occurs (output f) A B := by
  refine ⟨output_subshift f,?_,accepts_iff f⟩
  rw [completion]
  exact forced_minimum _

def finiteInput (s : Finset (Lattice d)) : Input d := fun u => decide (u ∈ s)

@[simp] theorem finiteInput_set (s : Finset (Lattice d)) :
    setOfInput (finiteInput s) = (s : Set (Lattice d)) := by
  ext u
  simp [setOfInput,finiteInput]

/-- Deciding consistency and producing a certified binary example
from an arbitrary finite list of positive and negative constraints. -/
theorem finite_solution (s t : Finset (Lattice d)) :
    compatible s t = true ↔
      Subshift (output (finiteInput s)) ∧
      (s : Set (Lattice d)) ⊆ spectrum (output (finiteInput s)) ∧
      (∀ v ∈ t, v ∉ spectrum (output (finiteInput s))) ∧
      ∀ A B, accepts (finiteInput s) A B = true ↔ Occurs (output (finiteInput s)) A B := by
  rw [compatible,decide_eq_true_eq,completion,finiteInput_set]
  simp only [ne_eq,implies_iff]
  exact ⟨fun h => ⟨output_subshift _,subset_forced _,h,accepts_iff _⟩,fun h => h.2.2.1⟩

/-- The family of spectra is closed in the space of Boolean functions
on the lattice with the product topology. -/
theorem closed_spectra :
    IsClosed {f : Input d | Realizable (setOfInput f)} := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro f hf
  change ¬Realizable (setOfInput f) at hf
  rw [finite_obstructions] at hf
  push Not at hf
  obtain ⟨s,z,hs,hz,he⟩ := hf
  let U : Set (Input d) := ⋂ w ∈ (s : Set (Lattice d)), {g | g w = true}
  let V : Set (Input d) := {g | g z ≠ true}
  have hu : IsOpen U := by
    apply s.finite_toSet.isOpen_biInter
    intro w _
    have hc : Continuous fun g : Input d => g w := continuous_apply _
    exact (isOpen_discrete ({true} : Set Bool)).preimage hc
  have hv : IsOpen V := by
    have hc : Continuous fun g : Input d => g z := continuous_apply _
    exact (isOpen_discrete ({true}ᶜ : Set Bool)).preimage hc
  refine ⟨U ∩ V,?_,hu.inter hv,mem_iInter₂.mpr (fun w hw => hs hw),hz⟩
  intro g hg h
  exact he ((finite_obstructions _).mp h s z
    (fun w hw => mem_iInter₂.mp hg.1 w hw) hg.2)

end LatticeTransitivity
