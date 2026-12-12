/-
Transitive translations forced by other transitive translations.
The intersection of any family of realizable spectra is again realizable.
-/
import RankRealize

set_option autoImplicit false
namespace LatticeTransitivity
open Set
variable {d : ℕ} {S T : Set (Lattice d)} {v w : Lattice d} {p : ℕ}

/-- Consequences that hold in every subshift whose spectrum contains S. -/
def forced (S : Set (Lattice d)) : Set (Lattice d) :=
  {v | ∀ T, Realizable T → S ⊆ T → v ∈ T}

theorem subset_forced (S : Set (Lattice d)) : S ⊆ forced S :=
  fun _ hv _ _ h => h hv

theorem Realizable.forced_eq (h : Realizable S) : forced S = S :=
  Subset.antisymm (fun _ hv => hv S h Subset.rfl) (subset_forced _)

/-- A nonzero character that vanishes at none of the required vectors. -/
def Separates (S : Set (Lattice d)) (θ : Lattice d →+ ZMod p) : Prop :=
  θ ≠ 0 ∧ ∀ w ∈ S, θ w ≠ 0

/-- The lines that contain no required vector. -/
def missing (S : Set (Lattice d)) := {u | ∀ w ∈ S, det u w ≠ 0}

def CompleteChoice (S : Set (Lattice d)) (χ : Family d) : Prop :=
  ∀ p, (χ p ≠ 0 → Separates S (χ p)) ∧
    ((∃ θ : Lattice d →+ ZMod p, Separates S θ) → χ p ≠ 0)

theorem complete_choice (S : Set (Lattice d)) : ∃ χ, CompleteChoice S χ := by
  classical
  have sel (p : ℕ) : ∃ ψ : Lattice d →+ ZMod p,
      (ψ ≠ 0 → Separates S ψ) ∧ ((∃ θ : Lattice d →+ ZMod p, Separates S θ) → ψ ≠ 0) := by
    by_cases e : ∃ θ : Lattice d →+ ZMod p, Separates S θ
    · obtain ⟨θ,h⟩ := e
      exact ⟨θ,fun _ => h, fun _ => h.1⟩
    · exact ⟨0,fun h => (h rfl).elim,fun f => (e f).elim⟩
  choose χ hχ using sel
  exact ⟨χ,hχ⟩

theorem on_required_line (hv : ∀ u ∈ missing S, det u v ≠ 0) :
    ∃ w ∈ S, det v w = 0 := by
  by_contra! he
  exact hv v he (by funext i j; simp [det, mul_comm])

/-- Transfer to any system containing the required translations. -/
theorem force_of_tests (hv : v ≠ 0) (hw : w ∈ S) (hpar : det v w = 0)
    (hsep : ∀ p : ℕ, p.Prime → (∃ θ : Lattice d →+ ZMod p, Separates S θ) →
      ∃ θ : Lattice d →+ ZMod p, θ v ≠ 0) : v ∈ forced S := by
  intro T ht hs
  obtain ⟨X,hx,rfl⟩ := (binary_iff T).mpr ((classification T).mp ht)
  by_cases hz : Trans X 0
  · intro U V hu hV
    obtain ⟨n, _, x, hX, hu', h'⟩ := hz U _ hu (hV.pre hx v)
    exact ⟨1,one_pos,x,hX,hu',by simpa [mem_preimage] using h'⟩
  obtain ⟨a,ha,b,he⟩ := parallel_coefficients hv hpar
  refine parallel_descent hx hz ?_ a ha (hs hw) b he
  rintro p hp ⟨θ,hθ⟩
  exact hsep p hp ⟨θ,hθ.1,fun z hz' => hθ.avoided hx (hs hz')⟩

/-- Only one separating character per prime is needed, even though many
different choices may be possible for the same initial data. -/
theorem forced_by_choice (h : (0:Lattice d) ∉ S) {χ : Family d}
    (hc : CompleteChoice S χ) : forced S = {v | Allowed (missing S) χ v} := by
  apply Subset.antisymm
  · intro v hv
    apply hv _ ((classification _).mpr (Or.inr ⟨missing S,χ,rfl⟩))
    intro w hw
    exact ⟨fun e => h (e ▸ hw),fun u hu => hu w hw,fun p _ e => ((hc p).1 e).2 w hw⟩
  · rintro v ⟨hne,hl,hp⟩
    obtain ⟨w,hw,he⟩ := on_required_line hl
    exact force_of_tests hne hw he (fun p pr hsep => ⟨χ p,hp p pr ((hc p).2 hsep)⟩)

theorem forced_of_zero (h : (0:Lattice d) ∈ S) : forced S = univ := by
  apply eq_univ_of_forall
  intro v T ht hs
  rcases (classification T).mp ht with rfl|⟨D,χ,rfl⟩
  · exact mem_univ _
  · exact ((hs h).1 rfl).elim

/-- Every set of required translations has a least realizable enlargement. -/
theorem forced_realizable (S : Set (Lattice d)) : Realizable (forced S) := by
  apply (classification _).mpr
  by_cases h : 0 ∈ S
  · exact Or.inl (forced_of_zero h)
  obtain ⟨χ,hχ⟩ := complete_choice S
  exact Or.inr ⟨missing S,χ,forced_by_choice h hχ⟩

/-- A family may be empty, in which case the intersection is everything. -/
theorem realizable_sInter (𝒮 : Set (Set (Lattice d))) (h : ∀ S ∈ 𝒮, Realizable S) :
    Realizable (⋂₀ 𝒮) := by
  have e : forced (⋂₀ 𝒮) = ⋂₀ 𝒮 := by
    refine Subset.antisymm ?_ (subset_forced _)
    intro v hv
    exact mem_sInter.mpr fun T ht => hv T (h T ht) (sInter_subset_of_mem ht)
  exact e ▸ forced_realizable (⋂₀ 𝒮)

/-- A single binary subshift can enforce all the negatives simultaneously. -/
theorem simultaneous (S N : Set (Lattice d)) :
    (∃ X : Set (Config d Bool), Subshift X ∧ S ⊆ spectrum X ∧
       ∀ z ∈ N, z ∉ spectrum X) ↔ ∀ z ∈ N, z ∉ forced S := by
  constructor
  · rintro ⟨X,hx,hs,hn⟩ z hz h
    exact hn z hz (h _ ((classification _).mpr (necessary hx)) hs)
  · intro hn
    obtain ⟨X,hx,he⟩ := (binary_iff _).mpr ((classification _).mp (forced_realizable S))
    exact ⟨X,hx,he.symm ▸ subset_forced S,he.symm ▸ hn⟩

end LatticeTransitivity
