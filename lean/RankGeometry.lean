import RankMarker

namespace LatticeTransitivity

open Set Filter

variable {d : ℕ}

/-- Place the second finite support at displacement `a`. -/
def glue (S T : Set (Lattice d)) (a : Lattice d) : Set (Lattice d) := {z | z ∈ S ∨ z - a ∈ T}

def Apart (S T : Set (Lattice d)) (a : Lattice d) : Prop := ∀ t ∈ T, t + a ∉ S

def Pure (S T : Set (Lattice d)) (a : Lattice d) : Prop :=
  ∀ i z, Mark (glue S T a) i z → Mark S i z ∨ Mark T i (z - a)

variable {S T : Set (Lattice d)} {a v : Lattice d}

theorem dual_nonzero (hv : v ≠ 0) : ∃ u, v u ≠ 0 := by
  by_contra! h
  exact hv (funext h)

theorem wide_apart {u : Fin (d + 1)} {R : ℤ}
    (hb : ∀ z ∈ S ∪ T, |z u| ≤ R) (hgap : 4 * R < |a u|) : Apart S T a := by
  intro t ht hz
  have h1 := abs_le.mp (hb t (Or.inr ht))
  have h2 := abs_le.mp (hb _ (Or.inl hz))
  rw [Pi.add_apply] at h2
  rw [lt_abs] at hgap
  omega

/-- If the two supports are far enough apart in just one linear coordinate,
a three-term progression cannot use points from both of them. -/
theorem wide_pure {u : Fin (d + 1)} {R : ℤ}
    (hb : ∀ z ∈ S ∪ T, |z u| ≤ R) (hgap : 4 * R < |a u|) : Pure S T a := by
  intro i z hm
  have hs (t : Lattice d) (ht : t ∈ S) := abs_le.mp (hb t (Or.inl ht))
  have ht (t : Lattice d) (hz : t - a ∈ T) :
      -R ≤ t u - a u ∧ t u - a u ≤ R := by
    rw [← Pi.sub_apply]
    exact abs_le.mp (hb _ (Or.inr hz))
  rw [lt_abs] at hgap
  have hd : z u + (z + step i + step i) u = 2 * (z + step i) u := by
    simp only [Pi.add_apply]
    ring
  obtain ⟨h0, h1, h2⟩ := hm
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl ⟨h0, h1, h2⟩
  · have := hs _ h0
    have := hs _ h1
    have := ht _ h2
    omega
  · have := hs _ h0
    have := ht _ h1
    have := hs _ h2
    omega
  · have := hs _ h0
    have := ht _ h1
    have := ht _ h2
    omega
  · have := ht _ h0
    have := hs _ h1
    have := hs _ h2
    omega
  · have := ht _ h0
    have := hs _ h1
    have := ht _ h2
    omega
  · have := ht _ h0
    have := ht _ h1
    have := hs _ h2
    omega
  · right
    refine ⟨h0, ?_, ?_⟩
    · rwa [show z - a + step i = z + step i - a by abel]
    · rwa [show z - a + step i + step i = z + step i + step i - a by abel]

theorem far_enough (hv : v ≠ 0) (hs : S.Finite) (ht : T.Finite) :
    ∀ᶠ n : ℤ in atTop, Apart S T (n • v) ∧ Pure S T (n • v) := by
  obtain ⟨u, hu⟩ := dual_nonzero hv
  obtain ⟨R, hR⟩ := ((hs.union ht).image (fun z => |z u|)).bddAbove
  have hb (z : Lattice d) (hz : z ∈ S ∪ T) : |z u| ≤ R := hR (mem_image_of_mem _ hz)
  apply (eventually_gt_atTop (4 * R)).mono
  intro n hn
  have hgap : 4 * R < |(n • v) u| := by
    have hp : 1 ≤ |v u| := by
      have := abs_pos.mpr hu
      omega
    rw [Pi.smul_apply, zsmul_eq_mul, Int.cast_id, abs_mul]
    exact hn.trans_le ((le_abs_self n).trans
      (le_mul_of_one_le_right (abs_nonneg _) hp))
  exact ⟨wide_apart hb hgap, wide_pure hb hgap⟩

theorem finitely_many_labels (hs : S.Finite) : {i | ∃ z, Mark S i z}.Finite := by
  have hi := ((hs.prod hs).image (fun q : Lattice d × (Lattice d) => q.2 - q.1)).preimage
    step_injective.injOn
  apply hi.subset
  rintro i ⟨z, hz, h1, _⟩
  exact ⟨(z, z + step i), ⟨hz, h1⟩, by simp⟩

end LatticeTransitivity
