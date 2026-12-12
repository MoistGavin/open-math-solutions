import DirectionPrime

namespace PlanarTransitivity

open Set

variable {A : Type} [TopologicalSpace A] {X U : Set (Config A)} {v w : G}
  {p : ℕ} {ψ : G →+ ZMod p}

theorem Obstruction.avoided (h : Subshift X) (ho : Obstruction X ψ) (hv : Trans X v) :
    ψ v ≠ 0 := by
  obtain ⟨hne, U, hu, hz⟩ := ho
  intro he
  apply hne
  ext z
  obtain ⟨a, ha⟩ := hv.approx h hu z
  have eq := hz _ ha
  rw [map_sub, map_zsmul, he, smul_zero, zero_sub, neg_eq_zero] at eq
  exact eq

/-- Choose one nontrivial obstruction when any exists. The subsequent descent
will show that a single choice at each prime suffices. -/
theorem choose_family (X : Set (Config A)) :
    ∃ χ : Family, ∀ p,
      (χ p ≠ 0 → Obstruction X (χ p)) ∧
      ((∃ ψ : G →+ ZMod p, Obstruction X ψ) → χ p ≠ 0) := by
  classical
  have hex (p : ℕ) : ∃ θ : G →+ ZMod p,
      (θ ≠ 0 → Obstruction X θ) ∧
      ((∃ ψ : G →+ ZMod p, Obstruction X ψ) → θ ≠ 0) := by
    by_cases hh : ∃ ψ : G →+ ZMod p, Obstruction X ψ
    · obtain ⟨θ, ht⟩ := hh
      exact ⟨θ, fun _ => ht, fun _ => ht.1⟩
    · exact ⟨0, fun h => (h rfl).elim, fun he => (hh he).elim⟩
  choose χ hχ using hex
  exact ⟨χ, hχ⟩

theorem parallel_coefficients (hv : v ≠ 0) (hdet : det v w = 0) :
    ∃ a : ℕ, 0 < a ∧ ∃ b : ℤ, (a : ℤ) • w = b • v := by
  have hd := sub_eq_zero.mp hdet
  have he : ∃ c : ℤ, c ≠ 0 ∧ ∃ d : ℤ, c • w = d • v := by
    by_cases h : v.1 = 0
    · have hn : v.2 ≠ 0 := by
        intro hz
        exact hv (Prod.ext h hz)
      refine ⟨v.2, hn, w.2, ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> simp only [zsmul_eq_mul, Int.cast_id]
      · rw [← hd, mul_comm]
      · exact mul_comm _ _
    · refine ⟨v.1, h, w.1, ?_⟩
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd] <;> simp only [zsmul_eq_mul, Int.cast_id]
      · exact mul_comm _ _
      · rw [hd, mul_comm]
  obtain ⟨c, hc, d, hcd⟩ := he
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact ⟨(-c).toNat, by omega, -d, by
      rw [Int.toNat_of_nonneg (by omega), neg_smul, hcd, neg_smul]⟩
  · exact ⟨c.toNat, by omega, d, by rwa [Int.toNat_of_nonneg hpos.le]⟩

/-- Transfer transitivity along a rational line. If a prime factor cannot be
absorbed into the transitive translation, a finite obstruction forces that
factor to cancel on both sides. -/
theorem parallel_descent (h : Subshift X) (hzero : ¬Trans X 0)
    (havoid : ∀ p : ℕ, p.Prime → (∃ ψ : G →+ ZMod p, Obstruction X ψ) →
      ∃ θ : G →+ ZMod p, θ v ≠ 0)
    (a : ℕ) (ha : 0 < a) (hw : Trans X w) (b : ℤ) (he : (a : ℤ) • w = b • v) :
    Trans X v := by
  induction a using Nat.strong_induction_on generalizing w b with
  | h a ih =>
    by_cases hone : a = 1
    · subst a
      simp only [Nat.cast_one, one_smul] at he
      rw [he] at hw
      have hb : b ≠ 0 := by
        intro hz
        rw [hz, zero_smul] at hw
        exact hzero hw
      exact hw.of_mul h hb
    obtain ⟨p, hp, c, rfl⟩ := Nat.exists_prime_and_dvd hone
    have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
    have hlt : c < p * c := by
      simpa using (mul_lt_mul_of_pos_right hp.one_lt hc)
    rw [Nat.cast_mul] at he
    by_cases hm : Trans X ((p : ℤ) • w)
    · rw [mul_comm (p : ℤ), mul_smul] at he
      exact ih c hlt hc hm b he
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨θ, hθ⟩ := havoid p hp (prime_obstruction h hw hm)
    have hbe : (b : ZMod p) = 0 := by
      have he' := congrArg θ he
      rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_mul,
        Int.cast_natCast, ZMod.natCast_self, zero_mul, zero_mul] at he'
      exact (mul_eq_zero.mp he'.symm).resolve_right hθ
    obtain ⟨d, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hbe
    rw [mul_smul, mul_smul] at he
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact ih c hlt hc hw d (smul_right_injective G hp' he)

theorem necessary (h : Subshift X) : SpectrumForm (spectrum X) := by
  classical
  by_cases hz : Trans X 0
  · left
    apply eq_univ_of_forall
    intro v U V hu hv
    obtain ⟨n, _, x, hx, hux, hsu⟩ := hz U _ hu (hv.pre h v)
    exact ⟨1, one_pos, x, hx, hux, by simpa [mem_preimage] using hsu⟩
  right
  obtain ⟨χ, hχ⟩ := choose_family X
  let D := {u : G | ∀ w, Trans X w → det u w ≠ 0}
  refine ⟨D, χ, ?_⟩
  ext v
  change Trans X v ↔ Allowed D χ v
  constructor
  · intro hv
    refine ⟨fun h0 => hz (h0 ▸ hv), fun u hu => hu v hv, fun p _ hp => ?_⟩
    exact ((hχ p).1 hp).avoided h hv
  · rintro ⟨hne, hl, hc⟩
    have hnot : ¬∀ w, Trans X w → det v w ≠ 0 := by
      intro hd
      exact hl v hd (by simp [det, mul_comm])
    push Not at hnot
    obtain ⟨w, hw, hd⟩ := hnot
    obtain ⟨a, ha, b, he⟩ := parallel_coefficients hne hd
    exact parallel_descent h hz (fun p hp hobs => ⟨χ p, hc p hp ((hχ p).2 hobs)⟩)
      a ha hw b he

end PlanarTransitivity
