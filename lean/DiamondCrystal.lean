/-
Relating the integer-coordinate graph to the triangular bilayers.
On the occupied cosets, the three signed interlayer displacements are
precisely those of least squared planar length.
-/
import DiamondSites

set_option autoImplicit false
namespace DiamondNet

/-- Consecutive close-packed layers have distinct positions. -/
def Legal (L : ℤ → ℤ) : Prop := ∀ i, L (i+1) % 3 ≠ L i % 3

/-- Integer coordinates in the triangular lattice translated by a
third of the diagonal for B or two thirds for C. -/
def Occupies (L : ℤ → ℤ) (k : ℤ) (p : Point) : Prop :=
  p.1 % 3 = L k % 3 ∧ p.2 % 3 = L k % 3

abbrev Crystal (L : ℤ → ℤ) := {a : Atom // Occupies L a.k a.p}

/-- Nine times squared distance in the plane of unit vectors at 60°. -/
def normPlane (u v : Point) : ℤ :=
  let x := v.1 - u.1
  let y := v.2 - u.2
  x^2 + x*y + y^2

theorem shift_norm (u v : Point) (s : Bool) (h : Shift s u v) : normPlane u v = 3 := by
  unfold normPlane
  cases s <;> simp [Shift] at h <;> rcases h with h|h|h <;> rw [h.1,h.2] <;> ring

theorem shift_occupies {L : ℤ → ℤ} (hl : Legal L) (k r : ℤ) (u v : Point)
    (h : Shift ((stacking L r).sign k) u v) :
    Occupies L k u ↔ Occupies L (k+1) v := by
  have := hl k
  simp only [stacking,Shift,decide_eq_true_eq] at h
  unfold Occupies
  split at h <;> omega

private theorem coord_bounds (x y : ℤ) (h : x^2 + x*y + y^2 ≤ 3) :
    -2 ≤ x ∧ x ≤ 2 ∧ -2 ≤ y ∧ y ≤ 2 ∧ (x ≠ -2 ∨ y ≠ -2) ∧ (x ≠ 2 ∨ y ≠ 2) := by
  have a : x^2 ≤ 4 := by nlinarith [sq_nonneg (x + 2*y)]
  have b : y^2 ≤ 4 := by nlinarith [sq_nonneg (y + 2*x)]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · by_contra! hx
    nlinarith
  · by_contra! hx
    nlinarith
  · by_contra! hy
    nlinarith
  · by_contra! hy
    nlinarith
  · by_contra! e
    norm_num [e.1,e.2] at h
  · by_contra! e
    norm_num [e.1,e.2] at h

theorem nearest_iff {L : ℤ → ℤ} (hl : Legal L) (k r : ℤ) (u v : Point)
    (hu : Occupies L k u) (hv : Occupies L (k+1) v) :
    normPlane u v ≤ 3 ↔ Shift ((stacking L r).sign k) u v := by
  constructor
  · intro h
    have d := coord_bounds (v.1-u.1) (v.2-u.2) h
    have := hl k
    unfold Occupies at hu hv
    simp only [stacking,Shift,decide_eq_true_eq]
    split <;> omega
  · intro e
    exact le_of_eq (shift_norm _ _ _ e)

theorem least_norm {L : ℤ → ℤ} (hl : Legal L) (k : ℤ) (u v : Point)
    (hu : Occupies L k u) (hv : Occupies L (k+1) v) : 3 ≤ normPlane u v := by
  by_contra! h
  exact h.ne (shift_norm _ _ _ ((nearest_iff hl k 0 u v hu hv).mp h.le))

/-- One vertical bond and the shortest oblique bonds. This description
does not use signs or a list of offsets. -/
def Neighbour {L : ℤ → ℤ} (v w : Crystal L) : Prop :=
  w.val.top = !v.val.top ∧
    ((v.val.k = w.val.k ∧ v.val.p = w.val.p) ∨
      (if v.val.top then w.val.k = v.val.k+1 ∧ normPlane v.val.p w.val.p = 3
       else v.val.k = w.val.k+1 ∧ normPlane w.val.p v.val.p = 3))

theorem neighbour_iff {L : ℤ → ℤ} (hl : Legal L) (r : ℤ) (v w : Crystal L) :
    Neighbour v w ↔ Adj (stacking L r).sign v.val w.val := by
  unfold Neighbour Adj
  apply and_congr_right
  intro _
  apply or_congr Iff.rfl
  split
  · apply and_congr_right
    intro e
    have hw := w.property
    rw [e] at hw
    exact ⟨fun h => (nearest_iff hl _ r _ _ v.property hw).mp h.le,
      fun h => shift_norm _ _ _ h⟩
  · apply and_congr_right
    intro e
    have hv := v.property
    rw [e] at hv
    exact ⟨fun h => (nearest_iff hl _ r _ _ w.property hv).mp h.le,
      fun h => shift_norm _ _ _ h⟩

theorem stays_in_crystal {L : ℤ → ℤ} (hl : Legal L) {r : ℤ} {v w : Atom}
    (hv : Occupies L v.k v.p) (h : Adj (stacking L r).sign v w) :
    Occupies L w.k w.p := by
  rcases h.2 with e|e
  · rwa [← e.1,← e.2]
  · split at e
    · rw [e.1]
      exact (shift_occupies hl _ _ _ _ e.2).mp hv
    · rw [e.1] at hv
      exact (shift_occupies hl _ _ _ _ e.2).mpr hv

def trip {L : ℤ → ℤ} (a : Crystal L) : ℕ → Crystal L → Prop
  | 0,v => v = a
  | n+1,v => ∃ w, trip a n w ∧ Neighbour w v

noncomputable def crystalCoord {L : ℤ → ℤ} (a : Crystal L) (n : ℕ) : ℕ :=
  {v | trip a n v ∧ ∀ j < n, ¬ trip a j v}.ncard

theorem walk_occupies {L : ℤ → ℤ} (hl : Legal L) (r : ℤ) (a : Crystal L)
    {n : ℕ} {v : Atom} (h : walk (stacking L r).sign a.val n v) : Occupies L v.k v.p := by
  induction n generalizing v with
  | zero => rw [walk] at h; rw [h]; exact a.property
  | succ n ih =>
    obtain ⟨w,hw,e⟩ := h
    exact stays_in_crystal hl (ih hw) e

theorem trip_iff {L : ℤ → ℤ} (hl : Legal L) (r : ℤ) (a : Crystal L)
    (n : ℕ) (v : Crystal L) :
    trip a n v ↔ walk (stacking L r).sign a.val n v.val := by
  induction n generalizing v with
  | zero => rw [trip,walk,Subtype.val_inj]
  | succ n ih =>
    constructor
    · rintro ⟨w,hw,e⟩
      exact ⟨_,(ih w).mp hw,(neighbour_iff hl r w v).mp e⟩
    · rintro ⟨w,hw,e⟩
      let b : Crystal L := ⟨w,walk_occupies hl r a hw⟩
      exact ⟨b,(ih b).mpr hw,(neighbour_iff hl r b v).mpr e⟩

theorem crystal_coord {L : ℤ → ℤ} (hl : Legal L) (r : ℤ) (a : Crystal L) (n : ℕ) :
    crystalCoord a n = coordAt (stacking L r).sign a.val n := by
  unfold crystalCoord coordAt
  apply Set.ncard_congr (fun v _ => v.val)
  · intro v h
    simpa only [Set.mem_ofPred_eq,trip_iff hl r] using h
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro v hv
    let b : Crystal L := ⟨v,walk_occupies hl r a hv.1⟩
    refine ⟨b,?_,rfl⟩
    simp only [Set.mem_ofPred_eq,trip_iff hl r]
    exact hv

theorem legal_residues {p : ℕ} {L : ℤ → ℤ} (h : ResidueLabel L p) (hp : 0 < p)
    (hc : ∀ i : Fin p, L (i.val+1) % 3 ≠ L i.val % 3) : Legal L := by
  intro i
  obtain ⟨j,e⟩ := residue hp i
  rw [h _ _ (e.add_right 1),h _ _ e]
  exact hc j

theorem abac_legal : Legal abac := legal_residues abac_labels (by decide) (by decide)

theorem abcacb_legal : Legal abcacb := legal_residues abcacb_labels (by decide) (by decide)

theorem a403005_crystal (a : Crystal abac) (ha : hexLayer abac a.val.k) (n : ℕ) :
    crystalCoord a n = coord net4 n :=
  (crystal_coord abac_legal 1 a n).trans (a403005_sites _ ha n)

theorem a403066_crystal (a : Crystal abcacb) (ha : hexLayer abcacb a.val.k) (n : ℕ) :
    crystalCoord a n = coord net6h n :=
  (crystal_coord abcacb_legal 0 a n).trans (a403066_sites _ ha n)

theorem a403291_crystal (a : Crystal abcacb) (ha : cubicByHex abcacb a.val.k a.val.top)
    (n : ℕ) : crystalCoord a n = coord net6c n :=
  (crystal_coord abcacb_legal 1 a n).trans (a403291_sites _ ha n)

end DiamondNet
