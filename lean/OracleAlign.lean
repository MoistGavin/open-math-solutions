import OracleSpace

namespace LatticeTransitivity.Oracle

open Set Filter

variable {d : ℕ} {f : Input d} {S T : Set (Lattice d)} {v : Lattice d}

/-- Rule on a pair of starts after discarding the finite-distance constraints.
For lines we can avoid all cross-piece collisions by taking the time large. -/
def Persistent (f : Input d) : Label d → Lattice d → Lattice d → Prop
  | .inl _, _, _ => True
  | .inr j, z, t =>
    let (p, c, b) := components j
    p.Prime → Winner f p c b → character d p c z = character d p c t

theorem eventually_rule (hne : v ≠ 0) (hv : f v = true) (i : Label d) (z t : Lattice d) :
    ∀ᶠ n : ℤ in atTop, Persistent f i z (t + n • v) → LocalRule f i z (t + n • v) := by
  cases i with
  | inl u =>
    by_cases hd : det u v = 0
    · apply (budget_large hne z t (Encodable.encode v)).mono
      intro n hn _ hl
      have he := hl (Encodable.encode v) hn
      rw [point_encode] at he
      exact (he hv hd).elim
    · by_cases hex : ∃ m : ℤ, det u z = det u (t + m • v)
      · obtain ⟨m, hm⟩ := hex
        apply (eventually_gt_atTop m).mono
        intro n hn _ _ he
        have eq := hm.symm.trans he
        rw [det_add, det_add, det_smul, det_smul, add_right_inj] at eq
        exact (hn.ne (smul_left_injective ℤ hd eq)).elim
      · exact Eventually.of_forall fun n _ _ he => (hex ⟨n, he⟩).elim
  | inr j =>
    let p := (components j).1
    let c := (components j).2.1
    by_cases hex : ∃ k, Rejected f p c k
    · obtain ⟨k, hk⟩ := hex
      exact (budget_large hne z t k).mono fun _ hn _ _ hl => (hl.2 k hn hk).elim
    · exact Eventually.of_forall fun _ h hp hl =>
        h hp ⟨hl.1, fun k hk => hex ⟨k, hk⟩⟩

theorem on_winner {p c b : ℕ} {z t : Lattice d}
    (h : Valid f S) (hp : p.Prime) (hw : Winner f p c b)
    (hz : Mark S (.inr (code p c b)) z) (ht : Mark S (.inr (code p c b)) t) :
    character d p c z = character d p c t := by
  have hr := h _ _ _ hz ht
  rw [LocalRule, decode_code] at hr
  exact hr hp ⟨hw.1, fun k _ => hw.2 k⟩

/-- Every surviving label at a prime is the same label, so the two finite
pieces can require only one residue at that prime. -/
theorem one_residue (hv : f v = true) (hs : Valid f S) (ht : Valid f T) (p : ℕ) :
    ∃ r : ZMod p, ∀ n : ℤ, (n : ZMod p) = r → ∀ c b, p.Prime → Winner f p c b →
      ∀ z t, Mark S (.inr (code p c b)) z → Mark T (.inr (code p c b)) t →
        character d p c z = character d p c (t + n • v) := by
  by_cases h : ∃ c b z t, p.Prime ∧ Winner f p c b ∧
      Mark S (.inr (code p c b)) z ∧ Mark T (.inr (code p c b)) t
  · obtain ⟨c, b, z, t, hp, hw, hz, ht'⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨(character d p c z - character d p c t) / character d p c v, ?_⟩
    intro n hn c' b' _ hw' a w ha hw''
    obtain ⟨rfl, rfl⟩ := winner_unique hw hw'
    rw [map_add, map_zsmul, zsmul_eq_mul, hn, div_mul_cancel₀ _ (winner_avoids hw hv),
      on_winner hs hp hw ha hz, on_winner ht hp hw hw'' ht']
    abel
  · exact ⟨0, fun _ _ c b hp hw z t hz ht' => (h ⟨c, b, z, t, hp, hw, hz, ht'⟩).elim⟩

def modulus : Label d → ℕ
  | .inl _ => 0
  | .inr j => (components j).1

theorem align (hne : v ≠ 0) (hv : f v = true) (hs : Valid f S) (ht : Valid f T)
    (fs : S.Finite) (ft : T.Finite) (Q : ℤ → Prop) (hq : ∀ᶠ n : ℤ in atTop, Q n) :
    ∃ n : ℤ, Q n ∧ ∀ i z t, Mark S i z → Mark T i t → LocalRule f i z (t + n • v) := by
  let I := {i | ∃ z, Mark S i z}
  have hi : I.Finite := finitely_many_labels fs
  let P := (modulus '' I) ∩ {p | Nat.Prime p}
  have hf : P.Finite := (hi.image modulus).inter_of_left _
  choose r hr using one_residue hv hs ht
  have he : ∀ᶠ n : ℤ in atTop, ∀ i ∈ I, ∀ z ∈ S, ∀ t ∈ T,
      Persistent f i z (t + n • v) → LocalRule f i z (t + n • v) :=
    (eventually_all_finite hi).mpr fun i _ =>
      (eventually_all_finite fs).mpr fun z _ =>
        (eventually_all_finite ft).mpr fun t _ => eventually_rule hne hv i z t
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.and he)
  obtain ⟨n, hn, hc⟩ := crt_large hf (fun _ h => h.2) r N
  obtain ⟨hqn, hall⟩ := hN n hn.le
  refine ⟨n, hqn, ?_⟩
  intro i z t hz ht'
  apply hall i ⟨z, hz⟩ z hz.1 t ht'.1
  cases i with
  | inl => trivial
  | inr j =>
    intro hp hw
    have hp' : (components j).1 ∈ P := ⟨⟨.inr j, ⟨z, hz⟩, rfl⟩, hp⟩
    apply hr (components j).1 n (hc _ hp') (components j).2.1 (components j).2.2 hp hw
    · rwa [code_decode]
    · rwa [code_decode]

theorem glue_valid {a : Lattice d} (hs : Valid f S) (ht : Valid f T)
    (hp : Pure S T a)
    (hc : ∀ i z t, Mark S i z → Mark T i t → LocalRule f i z (t + a)) :
    Valid f (glue S T a) := by
  intro i z t hz htm
  rcases hp i z hz with hz' | hz' <;> rcases hp i t htm with ht' | ht'
  · exact hs i z t hz' ht'
  · simpa using hc i z (t - a) hz' ht'
  · apply rule_symm
    simpa using hc i t (z - a) ht' hz'
  · simpa using (rule_add a).mpr (ht i _ _ hz' ht')

theorem trans_of_input (hne : v ≠ 0) (hv : f v = true) : Trans (space f) v := by
  rintro U V ⟨ho, x, hx, hxu⟩ ⟨ho', y, hy, hyv⟩
  obtain ⟨F, hf, hF⟩ := finite_window ho hxu
  obtain ⟨H, hh, hH⟩ := finite_window ho' hyv
  let S := F ∩ supp x
  let T := H ∩ supp y
  have hs : Valid f S := Valid.mono hx inter_subset_right
  have ht : Valid f T := Valid.mono hy inter_subset_right
  have fs : S.Finite := hf.inter_of_left _
  have ft : T.Finite := hh.inter_of_left _
  have hq : ∀ᶠ n : ℤ in atTop, 0 < n ∧ Apart F H (n • v) ∧ Pure S T (n • v) :=
    (eventually_gt_atTop 0).and (((far_enough hne hf hh).mono fun _ h => h.1).and
      ((far_enough hne fs ft).mono fun _ h => h.2))
  obtain ⟨n, ⟨hn, ha, hp⟩, hc⟩ := align hne hv hs ht fs ft _ hq
  let a := n • v
  let z := word (glue S T a)
  have he : supp z = glue S T a := supp_word _
  refine ⟨n, hn, z, ?_, hF _ ?_, hH _ ?_⟩
  · change Valid f (supp z)
    rw [he]
    exact glue_valid hs ht hp hc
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

end LatticeTransitivity.Oracle
