import RankBase

namespace LatticeTransitivity

open Set

variable {d : ℕ}

variable {A : Type} [TopologicalSpace A] {X U V W : Set (Config d A)} {v : Lattice d} {p : ℕ}

/-- A nontrivial finite character vanishing on the return set of one patch. -/
def Obstruction (X : Set (Config d A)) (χ : Lattice d →+ ZMod p) : Prop :=
  χ ≠ 0 ∧ ∃ U, Patch X U ∧ ∀ z, Hit X U U z → χ z = 0

def residues (X U : Set (Config d A)) (v : Lattice d) (p : ℕ) : Set (ZMod p) :=
  {r | ∃ k : ℤ, 0 < k ∧ Hit X U U (k • v) ∧ (k : ZMod p) = r}

/-- Shrink once so that no further shrinking can remove a residue. -/
theorem stable_residues (hw : Patch X W) (v : Lattice d) (p : ℕ) [NeZero p] :
    ∃ U, Patch X U ∧ U ⊆ W ∧
      ∀ B, Patch X B → B ⊆ U → residues X B v p = residues X U v p := by
  classical
  let Q (n : ℕ) := ∃ U, Patch X U ∧ U ⊆ W ∧ (residues X U v p).ncard = n
  have hex : ∃ n, Q n := ⟨_, W, hw, Subset.rfl, rfl⟩
  obtain ⟨U, hu, hs, hn⟩ := Nat.find_spec hex
  refine ⟨U, hu, hs, fun B hb hbu => eq_of_subset_of_ncard_le ?_ ?_⟩
  · rintro r ⟨k, hk, hh, he⟩
    exact ⟨k, hk, hh.mono hbu hbu, he⟩
  · rw [hn]
    exact Nat.find_min' hex ⟨B, hb, hbu.trans hs, rfl⟩

theorem residues_add (ho : IsOpen U)
    (hd : ∀ B, Patch X B → B ⊆ U → residues X B v p = residues X U v p)
    {r s : ZMod p} (hr : r ∈ residues X U v p) (hs : s ∈ residues X U v p) :
    r + s ∈ residues X U v p := by
  obtain ⟨a, ha, hhit, rfl⟩ := hr
  rw [← hd _ (hhit.patch ho ho) inter_subset_left] at hs
  obtain ⟨b, hb, ⟨x, hx, ⟨hu, _⟩, ⟨_, hu'⟩⟩, rfl⟩ := hs
  refine ⟨a + b, add_pos ha hb, ⟨x, hx, hu, ?_⟩, Int.cast_add _ _⟩
  rw [add_smul, ← shift_shift]
  exact hu'

theorem full_of_nonzero [Fact p.Prime] (R : Set (ZMod p))
    (ha : ∀ {r s : ZMod p}, r ∈ R → s ∈ R → r + s ∈ R)
    {r : ZMod p} (hr : r ∈ R) (hne : r ≠ 0) (s : ZMod p) : s ∈ R := by
  have hn : ∀ n : ℕ, ((n : ZMod p) + 1) * r ∈ R := by
    intro n
    induction n with
    | zero => simpa using hr
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ha ih hr
  have hq := hn (s / r - 1).val
  rwa [ZMod.natCast_zmod_val, sub_add_cancel, div_mul_cancel₀ _ hne] at hq

/-- A failed prime power produces a patch whose returns in the given direction
are all divisible by that prime. -/
theorem prime_patch (h : Subshift X) (hv : Trans X v) [Fact p.Prime]
    (hn : ¬Trans X ((p : ℤ) • v)) :
    ∃ U, Patch X U ∧ ∀ k : ℤ, Hit X U U (k • v) → (k : ZMod p) = 0 := by
  classical
  unfold Trans at hn
  push Not at hn
  obtain ⟨B, C, hb, hc, hno⟩ := hn
  obtain ⟨m, hm, hh⟩ := hv B C hb hc
  obtain ⟨U, hu, hus, hst⟩ := stable_residues (hh.patch hb.1 hc.1) v p
  have forbidden : -(m : ZMod p) ∉ residues X U v p := by
    rintro ⟨k, hk, ⟨x, hx, hux, huk⟩, hkm⟩
    have hcst : ((m + k : ℤ) : ZMod p) = 0 := by rw [Int.cast_add, hkm, add_neg_cancel]
    obtain ⟨b, hb'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcst
    have bpos : 0 < b := by
      have hpos : 0 < (p : ℤ) * b := hb' ▸ add_pos hm hk
      exact pos_of_mul_pos_right hpos (Int.natCast_nonneg _)
    refine hno b bpos ⟨x, hx, (hus hux).1, ?_⟩
    rw [← mul_smul, mul_comm b, ← hb', add_smul, ← shift_shift]
    exact (hus huk).2
  have hpos : ∀ k : ℤ, 0 < k → Hit X U U (k • v) → (k : ZMod p) = 0 := by
    intro k hk hh'
    by_contra hne
    exact forbidden (full_of_nonzero _ (residues_add hu.1 hst)
      ⟨k, hk, hh', rfl⟩ hne _)
  refine ⟨U, hu, fun k hh' => ?_⟩
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have hn := hpos (-k) (neg_pos.mpr hlt) (by rw [neg_smul]; exact hh'.flip h)
    simpa using hn
  · simp
  · exact hpos k hgt hh'

/-- A return modulo the transitive direction determines a unique residue. -/
theorem residue_unique (h : Subshift X) (hv : Trans X v) (ho : IsOpen U)
    (hr : ∀ k : ℤ, Hit X U U (k • v) → (k : ZMod p) = 0)
    {a b : ℤ} {z : Lattice d} (ha : Hit X U U (a • v - z)) (hb : Hit X U U (b • v - z)) :
    (a : ZMod p) = b := by
  obtain ⟨k, _, hk, hs⟩ := hv.bridge h ho ha (hb.flip h)
  have hd : ((a - b + k : ℤ) : ZMod p) = 0 := by
    apply hr
    rw [add_smul, sub_smul, show a • v - b • v = a • v - z + -(b • v - z) by abel]
    exact hs
  rwa [Int.cast_add, hr _ hk, add_zero, Int.cast_sub, sub_eq_zero] at hd

/-- Construct a finite character by taking the unique displacement residue. -/
theorem prime_obstruction (h : Subshift X) (hv : Trans X v) [Fact p.Prime]
    (hn : ¬Trans X ((p : ℤ) • v)) :
    ∃ χ : Lattice d →+ ZMod p, Obstruction X χ := by
  classical
  obtain ⟨U, hu, hr⟩ := prime_patch h hv hn
  choose a ha using fun z => hv.approx h hu z
  have hz : Hit X U U 0 := by
    obtain ⟨x, hx, hux⟩ := hu.2
    exact ⟨x, hx, hux, by simpa using hux⟩
  let χ : Lattice d →+ ZMod p := {
    toFun := fun z => ↑(a z)
    map_zero' := hr (a 0) (by simpa using ha 0)
    map_add' := by
      intro z w
      obtain ⟨k, _, hk, hs⟩ := hv.bridge h hu.1 (ha z) (ha w)
      have hd : Hit X U U ((a z + a w + k) • v - (z + w)) := by
        rw [add_smul, add_smul]
        convert hs using 1
        abel
      have eq := residue_unique h hv hu.1 hr (ha (z + w)) hd
      rwa [Int.cast_add, hr _ hk, add_zero, Int.cast_add] at eq
  }
  refine ⟨χ, ?_, U, hu, ?_⟩
  · have eq : χ v = 1 := by
      have he := residue_unique h hv hu.1 hr (ha v)
        (show Hit X U U ((1 : ℤ) • v - v) by simpa using hz)
      simpa [χ] using he
    intro he
    simp [he] at eq
  · intro z hh
    have he := residue_unique h hv hu.1 hr (ha z)
      (show Hit X U U ((0 : ℤ) • v - z) by simpa using hh.flip h)
    simpa [χ] using he

end LatticeTransitivity
