/-
There is always a finite witness to a forced translation. Consequently a
nonrealizable infinite specification already fails on some finite sample.
-/
import RankFinite

set_option autoImplicit false
namespace LatticeTransitivity
open Finset
variable {d : ℕ} {S T : Set (Lattice d)} {v : Lattice d} {s t : Finset (Lattice d)}

theorem forced_mono (h : S ⊆ T) : forced S ⊆ forced T :=
  fun _ he U hu ht => he U hu (h.trans ht)

theorem covers_mono {p : ℕ} (h : s ⊆ t) (hs : covers s p = true) : covers t p = true := by
  rw [covers,decide_eq_true_eq] at hs ⊢
  intro c
  obtain ⟨x,hx,e⟩ := hs c
  exact ⟨x,h hx,e⟩

/-- One witness per residue vector suffices at a fixed prime. -/
private theorem finite_coverage {p : ℕ}
    (h : ∀ θ : Lattice d →+ ZMod p, ∃ w ∈ S, θ w = 0) :
    ∃ t : Finset (Lattice d), ↑t ⊆ S ∧ covers t p = true := by
  have aux (c : Fin (d+1) → Fin p) := h (linear c)
  choose z hz he using aux
  refine ⟨univ.image z,?_,?_⟩
  · intro w hw
    obtain ⟨c,_,rfl⟩ := mem_image.mp hw
    exact hz c
  · rw [covers,decide_eq_true_eq]
    exact fun c => ⟨z c,mem_image.mpr ⟨c,mem_univ _,rfl⟩,he c⟩

theorem finite_witness (S : Set (Lattice d)) (v : Lattice d) :
    v ∈ forced S ↔ ∃ s : Finset (Lattice d), ↑s ⊆ S ∧ implies s v = true := by
  refine ⟨fun h => ?_,?_⟩
  · rcases (forced_iff _ _).mp h with hz|⟨hv,⟨w,hw,he⟩,hp⟩
    · refine ⟨{0},by simpa,?_⟩
      rw [implies,decide_eq_true_eq]
      exact Or.inl (mem_singleton_self _)
    have step (p : ℕ) : ∃ t : Finset (Lattice d), ↑t ⊆ S ∧
        (p.Prime → CommonDivisor p v → covers t p = true) := by
      by_cases e : p.Prime ∧ CommonDivisor p v
      · obtain ⟨t,ht,hc⟩ := finite_coverage (hp p e.1 e.2)
        exact ⟨t,ht,fun _ _ => hc⟩
      · exact ⟨∅,by simp,fun a b => (e ⟨a,b⟩).elim⟩
    choose t hsub hc using step
    let R := range (height v + 1)
    refine ⟨insert w (R.biUnion t),?_,?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hw
      obtain ⟨p,_,ht⟩ := mem_biUnion.mp hz
      exact hsub p ht
    · rw [implies,decide_eq_true_eq]
      refine Or.inr ⟨hv,⟨w,mem_insert_self _ _,he⟩,?_⟩
      intro p hpr hP hD
      refine covers_mono ?_ (hc p hP hD)
      intro z hz
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,hpr,hz⟩)
  · rintro ⟨s,hs,he⟩
    exact forced_mono hs ((implies_iff s v).mp he)

/-- Realizability is exactly the absence of finite, decidable obstructions. -/
theorem finite_obstructions (S : Set (Lattice d)) :
    Realizable S ↔ ∀ (s : Finset (Lattice d)) (v : Lattice d), ↑s ⊆ S →
      v ∉ S → compatible s {v} = true := by
  constructor
  · intro h s v hs hv
    rw [compatible,decide_eq_true_eq]
    intro z hz e
    rw [mem_singleton.mp hz] at e
    exact hv (((implies_iff _ _).mp e) S h hs)
  · intro h
    have he : forced S = S := by
      refine Set.Subset.antisymm ?_ (subset_forced _)
      intro v hv
      obtain ⟨s,hs,e⟩ := (finite_witness _ _).mp hv
      by_contra hn
      have q := h s v hs hn
      rw [compatible,decide_eq_true_eq] at q
      exact q v (mem_singleton_self _) e
    exact he ▸ forced_realizable S

end LatticeTransitivity
