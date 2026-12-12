import RankNec
import RankAlign
import Mathlib.Topology.Separation.Basic

namespace LatticeTransitivity

open Set Filter

variable {d : ℕ}

variable {D : Set (Lattice d)} {χ : Family d} {S T : Set (Lattice d)} {a v : Lattice d}

theorem glue_legal (hs : Legal D χ S) (ht : Legal D χ T)
    (hp : Pure S T a)
    (hc : ∀ i z t, Mark S i z → Mark T i t → Rule D χ i z (t + a)) :
    Legal D χ (glue S T a) := by
  intro i z t hz htm
  rcases hp i z hz with hz' | hz' <;> rcases hp i t htm with ht' | ht'
  · exact hs i z t hz' ht'
  · simpa using hc i z (t - a) hz' ht'
  · apply rule_symm
    simpa using hc i t (z - a) ht' hz'
  · simpa using (rule_add a).mpr (ht i _ _ hz' ht')

theorem finite_window {U : Set (Config d Bool)} {x : Config d Bool} (ho : IsOpen U) (hx : x ∈ U) :
    ∃ F : Set (Lattice d), F.Finite ∧ ∀ y : Config d Bool,
      (∀ z ∈ F, z ∈ supp y ↔ z ∈ supp x) → y ∈ U := by
  obtain ⟨F, W, hw, hs⟩ := isOpen_pi_iff.mp ho x hx
  refine ⟨F, F.finite_toSet, ?_⟩
  intro y hy
  apply hs
  rw [Set.mem_pi]
  intro z hz
  have he : y z = x z := by
    have hi : y z = true ↔ x z = true := hy z hz
    exact Bool.eq_iff_iff.mpr hi
  rw [he]
  exact (hw z hz).2

theorem binary_transitive (hv : Allowed D χ v) : Trans (binary D χ) v := by
  rintro U V ⟨ho, x, hx, hxu⟩ ⟨ho', y, hy, hyv⟩
  obtain ⟨F, hf, hF⟩ := finite_window ho hxu
  obtain ⟨H, hh, hH⟩ := finite_window ho' hyv
  let S := F ∩ supp x
  let T := H ∩ supp y
  have hs : Legal D χ S := Legal.mono hx inter_subset_right
  have ht : Legal D χ T := Legal.mono hy inter_subset_right
  have fs : S.Finite := hf.inter_of_left _
  have ft : T.Finite := hh.inter_of_left _
  have hq : ∀ᶠ n : ℤ in atTop, 0 < n ∧ Apart F H (n • v) ∧ Pure S T (n • v) :=
    (eventually_gt_atTop 0).and (((far_enough hv.1 hf hh).mono fun _ h => h.1).and
      ((far_enough hv.1 fs ft).mono fun _ h => h.2))
  obtain ⟨n, ⟨hn, ha, hp⟩, hc⟩ := align hv hs ht fs ft _ hq
  let a := n • v
  let z := word (glue S T a)
  have he : supp z = glue S T a := supp_word _
  refine ⟨n, hn, z, ?_, hF _ ?_, hH _ ?_⟩
  · change Legal D χ (supp z)
    rw [he]
    exact glue_legal hs ht hp hc
  · intro t ht'
    rw [he]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact (ha _ h.1 (by simpa [a] using ht')).elim
    · exact fun h => Or.inl ⟨ht', h⟩
  · intro t ht'
    change t + a ∈ supp z ↔ t ∈ supp y
    rw [he]
    constructor
    · rintro (h | h)
      · exact (ha _ ht' h.1).elim
      · simpa using h.2
    · intro h
      exact Or.inr (by simpa using (show t ∈ T from ⟨ht', h⟩))

/-- An explicit binary subshift realizes exactly the prescribed set. -/
theorem binary_spectrum (D : Set (Lattice d)) (χ : Family d) :
    spectrum (binary D χ) = {v | Allowed D χ v} := by
  ext v
  exact ⟨binary_avoids D χ, binary_transitive⟩

theorem singleton_realization :
    ∃ X : Set (Config d Bool), Subshift X ∧ spectrum X = univ := by
  let x : Config d Bool := fun _ => false
  refine ⟨{x}, ⟨singleton_nonempty _, isClosed_singleton, ?_⟩, ?_⟩
  · rintro z y (rfl : y = x)
    rfl
  · apply eq_univ_of_forall
    rintro v U V ⟨_, y, (rfl : y = x), hu⟩ ⟨_, z, (rfl : z = x), hv⟩
    exact ⟨1, one_pos, x, rfl, hu, hv⟩

/-- Binary realizability and the arithmetic description coincide. -/
theorem binary_iff (S : Set (Lattice d)) :
    (∃ X : Set (Config d Bool), Subshift X ∧ spectrum X = S) ↔ SpectrumForm S := by
  constructor
  · rintro ⟨X, h, rfl⟩
    exact necessary h
  · rintro (rfl | ⟨D, χ, rfl⟩)
    · exact singleton_realization
    · exact ⟨binary D χ, binary_subshift _ _, binary_spectrum _ _⟩

/-- Realizability over an arbitrary finite discrete alphabet. -/
def Realizable (S : Set (Lattice d)) : Prop :=
  ∃ A : Type, Finite A ∧ ∃ X : Set (Config d A),
    @Subshift d A ⊥ X ∧ @spectrum d A ⊥ X = S

/-- Full classification of the translation vectors giving transitive maps on
subshifts in arbitrary positive rank. No bound on the number of excluded lines or primes is needed. -/
theorem classification (S : Set (Lattice d)) : Realizable S ↔ SpectrumForm S := by
  constructor
  · rintro ⟨A, _, X, h, rfl⟩
    exact @necessary d A ⊥ X h
  · intro h
    exact ⟨Bool, inferInstance, (binary_iff S).mpr h⟩

end LatticeTransitivity
