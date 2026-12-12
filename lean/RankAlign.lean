import RankGeometry

namespace LatticeTransitivity

open Set Filter

variable {d : ℕ}

variable {D : Set (Lattice d)} {χ : Family d} {S T : Set (Lattice d)} {v : Lattice d}

theorem lines_align (hv : Allowed D χ v) (hs : S.Finite) (ht : T.Finite) :
    ∀ᶠ n : ℤ in atTop, ∀ u z t, Mark S (.inl u) z → Mark T (.inl u) t →
      Rule D χ (.inl u) z (t + n • v) := by
  let I := {u | ∃ z, Mark S (.inl u) z}
  have hi : I.Finite := (finitely_many_labels hs).preimage (f := Sum.inl)
    (Sum.inl_injective (β := ℕ)).injOn
  have hgood : ∀ᶠ n : ℤ in atTop, ∀ u ∈ I, ∀ z ∈ S, ∀ t ∈ T,
      Rule D χ (.inl u) z (t + n • v) := by
    refine (eventually_all_finite hi).mpr fun u _ =>
      (eventually_all_finite hs).mpr fun z _ =>
      (eventually_all_finite ht).mpr fun t _ => ?_
    by_cases hu : u ∈ D
    · have hd := hv.2.1 u hu
      by_cases hex : ∃ m : ℤ, det u z = det u (t + m • v)
      · obtain ⟨m, hm⟩ := hex
        apply (eventually_gt_atTop m).mono
        intro n hn _ he
        have eq := hm.symm.trans he
        rw [det_add, det_add, det_smul, det_smul, add_right_inj] at eq
        exact (hn.ne (smul_left_injective ℤ hd eq)).elim
      · exact Eventually.of_forall fun n _ he => (hex ⟨n, he⟩).elim
    · exact Eventually.of_forall fun _ h => (hu h).elim
  exact hgood.mono fun _ h u z t hz ht' => h u ⟨z, hz⟩ z hz.1 t ht'.1

/-- For each prime all cross-pairs impose the same congruence. -/
theorem one_congruence (hv : Allowed D χ v) (hs : Legal D χ S) (ht : Legal D χ T)
    (p : ℕ) : ∃ r : ZMod p, ∀ n : ℤ, (n : ZMod p) = r →
      ∀ z t, Mark S (.inr p) z → Mark T (.inr p) t → Rule D χ (.inr p) z (t + n • v) := by
  by_cases h : p.Prime ∧ χ p ≠ 0 ∧ (∃ z, Mark S (.inr p) z) ∧ (∃ t, Mark T (.inr p) t)
  · obtain ⟨hp, hne, ⟨s, hsm⟩, ⟨w, hwm⟩⟩ := h
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨(χ p s - χ p w) / χ p v, ?_⟩
    intro n hn z t hz ht' _
    have he := (hs _ _ _ hz hsm) hp
    have he' := (ht _ _ _ ht' hwm) hp
    rw [map_add, map_zsmul, zsmul_eq_mul, hn, div_mul_cancel₀ _ (hv.2.2 p hp hne), he, he']
    abel
  · refine ⟨0, ?_⟩
    intro n _ z t hz ht' hp
    have he : χ p = 0 := by
      by_contra hne
      exact h ⟨hp, hne, ⟨z, hz⟩, ⟨t, ht'⟩⟩
    simp [he]

/-- The finite Chinese remainder theorem with an arbitrary lower bound. -/
theorem crt_large {P : Set ℕ} (hf : P.Finite) (hp : ∀ p ∈ P, Nat.Prime p)
    (r : ∀ p : ℕ, ZMod p) (N : ℤ) :
    ∃ n : ℤ, N < n ∧ ∀ p ∈ P, (n : ZMod p) = r p := by
  classical
  let F := hf.toFinset
  have hprime (p : ℕ) (h : p ∈ F) : p.Prime := hp p (hf.mem_toFinset.mp h)
  have hco : (F : Set ℕ).Pairwise (Function.onFun Nat.Coprime (fun p : ℕ => p)) :=
    fun p hp' q hq' hn => (Nat.coprime_primes (hprime p hp') (hprime q hq')).mpr hn
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset (fun p => (r p).val) (fun p => p) F
    (fun p h => (hprime p h).ne_zero) hco
  let d := ∏ p ∈ F, p
  have hd : 0 < d := Finset.prod_pos fun p h => (hprime p h).pos
  refine ⟨((k + d * (N.toNat + 1) : ℕ) : ℤ), ?_, ?_⟩
  · have hlt := le_mul_of_one_le_left (Nat.zero_le (N.toNat + 1)) hd
    omega
  · intro p h
    have hF : p ∈ F := hf.mem_toFinset.mpr h
    have : NeZero p := ⟨(hp p h).ne_zero⟩
    have hcast : (d : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (Finset.dvd_prod_of_mem (fun p => p) hF)
    have hk' : (k : ZMod p) = ↑(r p).val := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hk p hF)
    rw [Int.cast_natCast, Nat.cast_add, Nat.cast_mul, hcast, zero_mul, add_zero, hk',
      ZMod.natCast_zmod_val]

/-- A large common time satisfying every constraint between the two pieces. -/
theorem align (hv : Allowed D χ v) (hs : Legal D χ S) (ht : Legal D χ T)
    (fs : S.Finite) (ft : T.Finite) (Q : ℤ → Prop) (hq : ∀ᶠ n : ℤ in atTop, Q n) :
    ∃ n : ℤ, Q n ∧ ∀ i z t, Mark S i z → Mark T i t → Rule D χ i z (t + n • v) := by
  choose r hr using one_congruence hv hs ht
  let P := {p | ∃ z, Mark S (.inr p) z} ∩ {p | Nat.Prime p}
  have hf : P.Finite := ((finitely_many_labels fs).preimage (f := Sum.inr)
    (Sum.inr_injective (α := (Lattice d))).injOn).inter_of_left _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hq.and (lines_align hv fs ft))
  obtain ⟨n, hn, hc⟩ := crt_large hf (fun _ h => h.2) r N
  obtain ⟨hqn, hlines⟩ := hN n hn.le
  refine ⟨n, hqn, ?_⟩
  rintro (u | p) z t hz ht'
  · exact hlines u z t hz ht'
  · exact fun hp => hr p n (hc p ⟨⟨z, hz⟩, hp⟩) z t hz ht' hp

end LatticeTransitivity
