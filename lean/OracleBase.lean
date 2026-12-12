import RankRealize

/-!
# A uniform finite-pattern test from the spectrum alone

The membership function for the desired spectrum is the only oracle. Each candidate
character acquires a label when all its predecessors have finite counterexamples.
The distances between starts bound the search for a counterexample to that candidate.
Thus every finite pattern can be checked directly. At most one label per prime
continues to impose a constraint at arbitrarily large distances.
-/

namespace LatticeTransitivity.Oracle

open Set Filter

variable {d p : ℕ}

abbrev Input (d : ℕ) := Lattice d → Bool

def setOfInput (f : Input d) : Set (Lattice d) := {v | f v = true}

def point (d k : ℕ) : Lattice d := (Encodable.decode (α := Lattice d) k).getD 0

@[simp] theorem point_encode (z : Lattice d) : point d (Encodable.encode z) = z := by
  simp [point, Encodable.encodek]

/-- All additive characters can be enumerated by integral coefficient vectors. -/
def character (d p c : ℕ) : Lattice d →+ ZMod p where
  toFun z := ∑ i, (z i : ZMod p) * (point d c i : ZMod p)
  map_zero' := by simp
  map_add' z w := by simp [add_mul, Finset.sum_add_distrib]

theorem exists_character [NeZero p] (ψ : Lattice d →+ ZMod p) :
    ∃ c : ℕ, character d p c = ψ := by
  let e (i : Fin (d + 1)) : Lattice d := Pi.single i 1
  let u : Lattice d := fun i => ((ψ (e i)).val : ℤ)
  refine ⟨Encodable.encode u, AddMonoidHom.ext fun z => ?_⟩
  have hz : z = ∑ i, z i • e i := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply, e, Pi.single_apply]
    simp
  change (∑ i, (z i : ZMod p) * (point d (Encodable.encode u) i : ZMod p)) = ψ z
  rw [point_encode]
  calc
    _ = ∑ i, ψ (z i • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul, zsmul_eq_mul]
      simp [u]
    _ = ψ z := by rw [← map_sum, ← hz]

/-- A symmetric, translation-invariant finite search budget. -/
def budget (z t : Lattice d) : ℕ :=
  Encodable.encode (z - t) + Encodable.encode (t - z)

theorem budget_comm (z t : Lattice d) : budget z t = budget t z := Nat.add_comm _ _

theorem budget_add (z t a : Lattice d) : budget (z + a) (t + a) = budget z t := by
  simp [budget]

theorem budget_large {v : Lattice d} (hv : v ≠ 0) (z t : Lattice d) (k : ℕ) :
    ∀ᶠ n : ℤ in atTop, k ≤ budget z (t + n • v) := by
  let code (n : ℤ) := Encodable.encode (z - (t + n • v))
  have hi : Function.Injective code := by
    intro n m he
    have h := Encodable.encode_injective he
    exact smul_left_injective ℤ hv (add_left_cancel (sub_right_inj.mp h))
  have hf : (code ⁻¹' Iic k).Finite := (finite_Iic k).preimage hi.injOn
  obtain ⟨N, hN⟩ := hf.bddAbove
  apply (eventually_gt_atTop N).mono
  intro n hn
  have h : k < code n := lt_of_not_ge fun hle => hn.not_ge (hN (show n ∈ code ⁻¹' Iic k from hle))
  exact h.le.trans (Nat.le_add_right _ _)

def Rejected (f : Input d) (p c k : ℕ) : Prop :=
  f (point d k) = true ∧ character d p c (point d k) = 0

def Earlier (f : Input d) (p c b : ℕ) : Prop :=
  ∀ j < c, ∃ k ≤ b, Rejected f p j k

def Starts (f : Input d) (p c b : ℕ) : Prop :=
  Earlier f p c b ∧ ∀ a < b, ¬Earlier f p c a

def Winner (f : Input d) (p c b : ℕ) : Prop :=
  Starts f p c b ∧ ∀ k, ¬Rejected f p c k

variable {f : Input d} {c b : ℕ}

theorem winner_avoids (hw : Winner f p c b) {v : Lattice d} (hv : f v = true) :
    character d p c v ≠ 0 := by
  intro he
  apply hw.2 (Encodable.encode v)
  simpa [Rejected] using And.intro hv he

theorem winner_unique {c' b' : ℕ} (hw : Winner f p c b) (hw' : Winner f p c' b') :
    c = c' ∧ b = b' := by
  rcases lt_trichotomy c c' with hlt | rfl | hgt
  · obtain ⟨k, _, hk⟩ := hw'.1.1 c hlt
    exact (hw.2 k hk).elim
  · refine ⟨rfl, ?_⟩
    exact le_antisymm (le_of_not_gt fun h => hw.1.2 b' h hw'.1.1)
      (le_of_not_gt fun h => hw'.1.2 b h hw.1.1)
  · obtain ⟨k, _, hk⟩ := hw.1.1 c' hgt
    exact (hw'.2 k hk).elim

theorem winner_exists [NeZero p] {ψ : Lattice d →+ ZMod p}
    (hψ : ∀ v, f v = true → ψ v ≠ 0) : ∃ c b, Winner f p c b := by
  classical
  have hex : ∃ c : ℕ, ∀ k, ¬Rejected f p c k := by
    obtain ⟨c, rfl⟩ := exists_character ψ
    exact ⟨c, fun _ h => hψ _ h.1 h.2⟩
  let c := Nat.find hex
  have hprev : ∀ j < c, ∃ k, Rejected f p j k := by
    intro j hj
    by_contra! h
    exact Nat.find_min hex hj h
  have he : ∃ b, Earlier f p c b := by
    let k (j : ℕ) := if h : j < c then Nat.find (hprev j h) else 0
    refine ⟨(Finset.range c).sup k, fun j hj => ⟨k j, Finset.le_sup (Finset.mem_range.mpr hj), ?_⟩⟩
    simpa [k, hj] using Nat.find_spec (hprev j hj)
  exact ⟨c, Nat.find he, ⟨Nat.find_spec he, fun _ h => Nat.find_min he h⟩, Nat.find_spec hex⟩

/-- Decode a natural label into a prime, a character index and its activation stage. -/
def components (j : ℕ) : ℕ × ℕ × ℕ :=
  ((Nat.unpair j).1, Nat.unpair (Nat.unpair j).2)

def code (p c b : ℕ) : ℕ := Nat.pair p (Nat.pair c b)

@[simp] theorem decode_code (p c b : ℕ) : components (code p c b) = (p, c, b) := by
  simp [components, code, Nat.unpair_pair]

theorem code_decode (j : ℕ) :
    code (components j).1 (components j).2.1 (components j).2.2 = j := by
  simp [components, code, Nat.pair_unpair]

def LiveLine (f : Input d) (u : Lattice d) (B : ℕ) : Prop :=
  ∀ k ≤ B, f (point d k) = true → det u (point d k) ≠ 0

def LivePrime (f : Input d) (p c b B : ℕ) : Prop :=
  Starts f p c b ∧ ∀ k ≤ B, ¬Rejected f p c k

def LocalRule (f : Input d) : Label d → Lattice d → Lattice d → Prop
  | .inl u, z, t => LiveLine f u (budget z t) → det u z = det u t → z = t
  | .inr j, z, t =>
    let (p, c, b) := components j
    p.Prime → LivePrime f p c b (budget z t) → character d p c z = character d p c t

def Valid (f : Input d) (S : Set (Lattice d)) : Prop :=
  ∀ i z t, Mark S i z → Mark S i t → LocalRule f i z t

def space (f : Input d) : Set (Config d Bool) := {x | Valid f (supp x)}

end LatticeTransitivity.Oracle
