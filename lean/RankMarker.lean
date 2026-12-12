import RankBase

namespace LatticeTransitivity

open Set

variable {d : ℕ}

abbrev Label (d : ℕ) := (Lattice d) ⊕ ℕ

def step (i : Label d) : Lattice d := fun _ => (Encodable.encode i : ℤ) + 1

theorem step_pos (i : Label d) : 0 < step i 0 := by
  simp [step]

theorem step_injective : Function.Injective (step (d := d)) := by
  intro i j h
  apply Encodable.encode_injective
  simpa [step] using congrFun h 0

/-- Three ones in arithmetic progression encode one label by their step. -/
def Mark (S : Set (Lattice d)) (i : Label d) (z : Lattice d) : Prop :=
  z ∈ S ∧ z + step i ∈ S ∧ z + step i + step i ∈ S

def Rule (D : Set (Lattice d)) (χ : Family d) : Label d → (Lattice d) → (Lattice d) → Prop
  | .inl u, z, t => u ∈ D → det u z = det u t → z = t
  | .inr p, z, t => p.Prime → χ p z = χ p t

def Legal (D : Set (Lattice d)) (χ : Family d) (S : Set (Lattice d)) : Prop :=
  ∀ i z t, Mark S i z → Mark S i t → Rule D χ i z t

def supp (x : Config d Bool) : Set (Lattice d) := {z | x z = true}

noncomputable def word (S : Set (Lattice d)) : Config d Bool := by
  classical
  exact fun z => decide (z ∈ S)

@[simp] theorem supp_word (S : Set (Lattice d)) : supp (word S) = S := by
  ext z
  simp [supp, word]

def binary (D : Set (Lattice d)) (χ : Family d) : Set (Config d Bool) :=
  {x | Legal D χ (supp x)}

def markerOpen (i : Label d) (z : Lattice d) : Set (Config d Bool) :=
  {x | Mark (supp x) i z}

theorem marker_open (i : Label d) (z : Lattice d) : IsOpen (markerOpen i z) := by
  have ho (t : Lattice d) : IsOpen {x : Config d Bool | x t = true} :=
    (isOpen_discrete ({true} : Set Bool)).preimage
      (show Continuous (fun x : Config d Bool => x t) from continuous_apply t)
  exact (ho z).inter ((ho _).inter (ho _))

variable {D : Set (Lattice d)} {χ : Family d} {S T : Set (Lattice d)} {i : Label d} {z t : Lattice d}

theorem Mark.mono (h : Mark S i z) (hs : S ⊆ T) : Mark T i z :=
  ⟨hs h.1, hs h.2.1, hs h.2.2⟩

theorem Legal.mono (h : Legal D χ T) (hs : S ⊆ T) : Legal D χ S :=
  fun i z t hz ht => h i z t (hz.mono hs) (ht.mono hs)

theorem det_add (u z t : Lattice d) : det u (z + t) = det u z + det u t := by
  funext i j
  simp only [det, Pi.add_apply]
  ring

theorem det_smul (u t : Lattice d) (n : ℤ) : det u (n • t) = n • det u t := by
  funext i j
  simp only [det, Pi.smul_apply]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

theorem rule_symm (h : Rule D χ i z t) : Rule D χ i t z := by
  cases i with
  | inl u => exact fun hu he => (h hu he.symm).symm
  | inr p => exact fun hp => (h hp).symm

theorem rule_add (a : Lattice d) : Rule D χ i (z + a) (t + a) ↔ Rule D χ i z t := by
  cases i <;> simp [Rule, det_add, map_add]

theorem mark_shift (i : Label d) (z a : Lattice d) (x : Config d Bool) :
    Mark (supp (shift a x)) i z ↔ Mark (supp x) i (z + a) := by
  simp only [Mark, supp, mem_ofPred_eq, shift]
  rw [show z + step i + a = z + a + step i by abel,
      show z + step i + step i + a = z + a + step i + step i by abel]

theorem binary_subshift (D : Set (Lattice d)) (χ : Family d) : Subshift (binary D χ) := by
  refine ⟨⟨word ∅, ?_⟩, ?_, ?_⟩
  · change Legal _ _ (supp (word ∅))
    rw [supp_word]
    exact fun _ _ _ hz _ => (notMem_empty _ hz.1).elim
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    change ¬Legal D χ (supp x) at hx
    unfold Legal at hx
    push Not at hx
    obtain ⟨i, z, t, hz, ht, hfail⟩ := hx
    exact ⟨markerOpen i z ∩ markerOpen i t,
      fun _ hy hl => hfail (hl i z t hy.1 hy.2),
      (marker_open _ _).inter (marker_open _ _), hz, ht⟩
  · intro a x hx i z t hz ht
    apply (rule_add a).mp
    exact hx i _ _ ((mark_shift i z a x).mp hz) ((mark_shift i t a x).mp ht)

/-- A configuration consisting of just one marked triple cannot carry a second
triple at a different start. This makes every test cylinder nonempty. -/
theorem three_start {j : Label d} {s : Lattice d}
    (h : Mark {s, s + step j, s + step j + step j} i z) : z = s := by
  obtain ⟨hz, h1, h2⟩ := h
  simp only [mem_insert_iff, mem_singleton_iff] at hz h1 h2
  have hpos := step_pos i
  have hp := step_pos j
  rcases hz with rfl | hz | hz
  · rfl
  all_goals
    have h0 := congrFun hz 0
    have h1' := h1.imp (congrArg (fun w : Lattice d => w 0)) (Or.imp (congrArg (fun w : Lattice d => w 0)) (congrArg (fun w : Lattice d => w 0)))
    have h2' := h2.imp (congrArg (fun w : Lattice d => w 0)) (Or.imp (congrArg (fun w : Lattice d => w 0)) (congrArg (fun w : Lattice d => w 0)))
    simp only [Pi.add_apply] at h0 h1' h2'
    omega

theorem marker_patch (D : Set (Lattice d)) (χ : Family d) (i : Label d) (s : Lattice d) :
    Patch (binary D χ) (markerOpen i s) := by
  let S : Set (Lattice d) := {s, s + step i, s + step i + step i}
  refine ⟨marker_open _ _, word S, ?_, ?_⟩
  · change Legal D χ (supp (word S))
    rw [supp_word]
    intro j z t hz ht
    rw [three_start hz, three_start ht]
    cases j <;> simp [Rule]
  · change Mark (supp (word S)) i s
    rw [supp_word]
    simp [Mark, S]

theorem binary_avoids (D : Set (Lattice d)) (χ : Family d) {v : Lattice d}
    (hv : Trans (binary D χ) v) : Allowed D χ v := by
  have hm (i : Label d) (s : Lattice d) : ∃ n : ℤ, 0 < n ∧ Rule D χ i 0 (s + n • v) := by
    obtain ⟨n, hn, x, hx, h0, h1⟩ := hv _ _ (marker_patch D χ i 0) (marker_patch D χ i s)
    exact ⟨n, hn, hx i _ _ h0 ((mark_shift i s _ x).mp h1)⟩
  have hn : v ≠ 0 := by
    intro he
    subst v
    let i : Label d := .inl 0
    obtain ⟨a, _, y, _, hyu, hyv⟩ := hv _ _ (marker_patch D χ i 0)
      (show Patch (binary D χ) {y | y 0 = false} from
        ⟨(isOpen_discrete ({false} : Set Bool)).preimage
            (show Continuous (fun x : Config d Bool => x 0) from continuous_apply 0),
          word ∅, by
            change Legal _ _ (supp (word ∅))
            rw [supp_word]
            exact fun _ _ _ hz _ => (notMem_empty _ hz.1).elim,
          by simp [word]⟩)
    have hyt : y 0 = true := (show Mark (supp y) i 0 from hyu).1
    change shift (a • (0 : Lattice d)) y 0 = false at hyv
    simp [hyt] at hyv
  refine ⟨hn, ?_, ?_⟩
  · intro u hu he
    obtain ⟨n, hn', hr⟩ := hm (.inl u) 0
    have eq := hr hu (by rw [zero_add, det_smul, he, smul_zero]; funext i j; simp [det])
    rw [zero_add] at eq
    exact smul_ne_zero hn'.ne' hn eq.symm
  · intro p hp hχ he
    apply hχ
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨n, _, hr⟩ := hm (.inr p) z
    have eq := hr hp
    rw [map_zero, map_add, map_zsmul, he, smul_zero, add_zero] at eq
    exact eq.symm

end LatticeTransitivity
