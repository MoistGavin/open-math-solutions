import OracleBase

namespace LatticeTransitivity.Oracle

open Set

variable {d : ℕ} {f : Input d} {S T : Set (Lattice d)} {i : Label d} {z t v : Lattice d}

theorem rule_refl (f : Input d) (i : Label d) (z : Lattice d) : LocalRule f i z z := by
  cases i <;> simp [LocalRule]

theorem rule_symm (h : LocalRule f i z t) : LocalRule f i t z := by
  cases i with
  | inl u =>
    rw [LocalRule, budget_comm]
    exact fun hu he => (h hu he.symm).symm
  | inr j =>
    rw [LocalRule, budget_comm]
    exact fun hp ha => (h hp ha).symm

theorem rule_add (a : Lattice d) :
    LocalRule f i (z + a) (t + a) ↔ LocalRule f i z t := by
  cases i <;> simp [LocalRule, budget_add, det_add, map_add]

theorem Valid.mono (h : Valid f T) (hs : S ⊆ T) : Valid f S :=
  fun i z t hz ht => h i z t (hz.mono hs) (ht.mono hs)

theorem empty_word (f : Input d) : word ∅ ∈ space f := by
  change Valid f (supp (word ∅))
  rw [supp_word]
  exact fun _ _ _ hz _ => (notMem_empty _ hz.1).elim

theorem subshift (f : Input d) : Subshift (space f) := by
  refine ⟨⟨word ∅, empty_word f⟩, ?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    change ¬Valid f (supp x) at hx
    unfold Valid at hx
    push Not at hx
    obtain ⟨i, z, t, hz, ht, hfail⟩ := hx
    exact ⟨markerOpen i z ∩ markerOpen i t,
      fun _ hy hl => hfail (hl i z t hy.1 hy.2),
      (marker_open _ _).inter (marker_open _ _), hz, ht⟩
  · intro a x hx i z t hz ht
    apply (rule_add a).mp
    exact hx i _ _ ((mark_shift i z a x).mp hz) ((mark_shift i t a x).mp ht)

theorem marker_patch (f : Input d) (i : Label d) (s : Lattice d) :
    Patch (space f) (markerOpen i s) := by
  let S : Set (Lattice d) := {s, s + step i, s + step i + step i}
  refine ⟨marker_open _ _, word S, ?_, ?_⟩
  · change Valid f (supp (word S))
    rw [supp_word]
    intro j z t hz ht
    rw [three_start hz, three_start ht]
    exact rule_refl _ _ _
  · change Mark (supp (word S)) i s
    rw [supp_word]
    simp [Mark, S]

theorem trans_rule (hv : Trans (space f) v) (i : Label d) (s : Lattice d) :
    ∃ n : ℤ, 0 < n ∧ LocalRule f i 0 (s + n • v) := by
  obtain ⟨n, hn, x, hx, h0, h1⟩ := hv _ _ (marker_patch f i 0) (marker_patch f i s)
  exact ⟨n, hn, hx i _ _ h0 ((mark_shift i s _ x).mp h1)⟩

theorem trans_ne_zero (hv : Trans (space f) v) : v ≠ 0 := by
  intro he
  subst v
  let i : Label d := .inl 0
  obtain ⟨a, _, y, _, hyu, hyv⟩ := hv _ _ (marker_patch f i 0)
    (show Patch (space f) {y | y 0 = false} from
      ⟨(isOpen_discrete ({false} : Set Bool)).preimage
          (show Continuous (fun x : Config d Bool => x 0) from continuous_apply 0),
        word ∅, empty_word f, by simp [word]⟩)
  have hyt : y 0 = true := (show Mark (supp y) i 0 from hyu).1
  change shift (a • (0 : Lattice d)) y 0 = false at hyv
  simp [hyt] at hyv

/-- If no input vector meets a rational line, its line constraint holds at every scale. -/
theorem trans_meets_input (hv : Trans (space f) v) :
    ∃ w, f w = true ∧ det v w = 0 := by
  by_contra! h
  obtain ⟨n, hn, hr⟩ := trans_rule hv (.inl v) 0
  have hd : det v v = 0 := by funext i j; simp [det, mul_comm]
  have he := hr (fun k _ => h _) (by
    rw [zero_add, det_smul, hd, smul_zero]
    funext i j
    simp [det])
  rw [zero_add] at he
  exact smul_ne_zero hn.ne' (trans_ne_zero hv) he.symm

theorem trans_avoids_winner {p c b : ℕ} (hp : p.Prime) (hw : Winner f p c b)
    (hv : Trans (space f) v) : character d p c v ≠ 0 := by
  obtain ⟨w, hf, _⟩ := trans_meets_input hv
  obtain ⟨n, _, hr⟩ := trans_rule hv (.inr (code p c b)) w
  rw [LocalRule, decode_code] at hr
  have eq := hr hp ⟨hw.1, fun k _ => hw.2 k⟩
  intro he
  rw [map_zero, map_add, map_zsmul, he, smul_zero, add_zero] at eq
  exact winner_avoids hw hf eq.symm

/-- For a realizable input excluding zero, every transitive vector of the
uniform construction belongs to the requested spectrum. -/
theorem trans_imp (h : SpectrumForm (setOfInput f)) (hz : f 0 ≠ true)
    (hv : Trans (space f) v) : f v = true := by
  obtain ⟨X, hx, hs⟩ := (binary_iff _).mpr h
  have hf (w : Lattice d) : Trans X w ↔ f w = true := by
    change w ∈ spectrum X ↔ _
    rw [hs]
    rfl
  obtain ⟨w, hfw, hd⟩ := trans_meets_input hv
  obtain ⟨a, ha, b, he⟩ := parallel_coefficients (trans_ne_zero hv) hd
  apply (hf v).mp
  refine parallel_descent hx (fun h0 => hz ((hf 0).mp h0)) ?_ a ha ((hf w).mpr hfw) b he
  rintro p hp ⟨ψ, hψ⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, b, hw⟩ := winner_exists (ψ := ψ)
    (fun w hw => hψ.avoided hx ((hf w).mpr hw))
  exact ⟨character d p c, trans_avoids_winner hp hw hv⟩

end LatticeTransitivity.Oracle
