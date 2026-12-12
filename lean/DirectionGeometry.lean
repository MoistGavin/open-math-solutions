import DirectionMarker

namespace PlanarTransitivity

open Set Filter

/-- Place the second finite support at displacement `a`. -/
def glue (S T : Set G) (a : G) : Set G := {z | z ∈ S ∨ z - a ∈ T}

def Apart (S T : Set G) (a : G) : Prop := ∀ t ∈ T, t + a ∉ S

def Pure (S T : Set G) (a : G) : Prop :=
  ∀ i z, Mark (glue S T a) i z → Mark S i z ∨ Mark T i (z - a)

variable {S T : Set G} {a v : G}

theorem det_sub (u z t : G) : det u (z - t) = det u z - det u t := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

theorem dual_nonzero (hv : v ≠ 0) : ∃ u : G, det u v ≠ 0 := by
  by_cases h : v.1 = 0
  · have he : v.2 ≠ 0 := fun h0 => hv (Prod.ext h h0)
    exact ⟨(1, 0), by simpa [det] using he⟩
  · exact ⟨(0, 1), by simpa [det] using h⟩

theorem wide_apart {u : G} {R : ℤ}
    (hb : ∀ z ∈ S ∪ T, |det u z| ≤ R) (hgap : 4 * R < |det u a|) : Apart S T a := by
  intro t ht hz
  have h1 := abs_le.mp (hb t (Or.inr ht))
  have h2 := abs_le.mp (hb _ (Or.inl hz))
  rw [det_add] at h2
  rw [lt_abs] at hgap
  omega

/-- If the two supports are far enough apart in just one linear coordinate,
a three-term progression cannot use points from both of them. -/
theorem wide_pure {u : G} {R : ℤ}
    (hb : ∀ z ∈ S ∪ T, |det u z| ≤ R) (hgap : 4 * R < |det u a|) : Pure S T a := by
  intro i z hm
  have hs (t : G) (ht : t ∈ S) := abs_le.mp (hb t (Or.inl ht))
  have ht (t : G) (hz : t - a ∈ T) :
      -R ≤ det u t - det u a ∧ det u t - det u a ≤ R := by
    rw [← det_sub]
    exact abs_le.mp (hb _ (Or.inr hz))
  rw [lt_abs] at hgap
  have hd : det u z + det u (z + step i + step i) = 2 * det u (z + step i) := by
    simp only [det_add]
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
  obtain ⟨R, hR⟩ := ((hs.union ht).image (fun z => |det u z|)).bddAbove
  have hb (z : G) (hz : z ∈ S ∪ T) : |det u z| ≤ R := hR (mem_image_of_mem _ hz)
  apply (eventually_gt_atTop (4 * R)).mono
  intro n hn
  have hgap : 4 * R < |det u (n • v)| := by
    have hp : 1 ≤ |det u v| := by
      have := abs_pos.mpr hu
      omega
    rw [det_smul, abs_mul]
    exact hn.trans_le ((le_abs_self n).trans
      (le_mul_of_one_le_right (abs_nonneg _) hp))
  exact ⟨wide_apart hb hgap, wide_pure hb hgap⟩

theorem finitely_many_labels (hs : S.Finite) : {i | ∃ z, Mark S i z}.Finite := by
  have hi := ((hs.prod hs).image (fun q : G × G => q.2 - q.1)).preimage
    step_injective.injOn
  apply hi.subset
  rintro i ⟨z, hz, h1, _⟩
  exact ⟨(z, z + step i), ⟨hz, h1⟩, by simp⟩

end PlanarTransitivity
