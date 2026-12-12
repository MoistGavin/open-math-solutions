import RankPrime

namespace LatticeTransitivity

open Set

variable {d : ℕ}

variable {A : Type} [TopologicalSpace A] {X U : Set (Config d A)} {v w : Lattice d}
  {p : ℕ} {ψ : Lattice d →+ ZMod p}

theorem Obstruction.avoided (h : Subshift X) (ho : Obstruction X ψ) (hv : Trans X v) :
    ψ v ≠ 0 := by
  obtain ⟨hne, U, hu, hz⟩ := ho
  intro he
  apply hne
  refine AddMonoidHom.ext fun z => ?_
  obtain ⟨a, ha⟩ := hv.approx h hu z
  have eq := hz _ ha
  rw [map_sub, map_zsmul, he, smul_zero, zero_sub, neg_eq_zero] at eq
  exact eq

/-- Choose one nontrivial obstruction when any exists. The subsequent descent
will show that a single choice at each prime suffices. -/
theorem choose_family (X : Set (Config d A)) :
    ∃ χ : Family d, ∀ p,
      (χ p ≠ 0 → Obstruction X (χ p)) ∧
      ((∃ ψ : Lattice d →+ ZMod p, Obstruction X ψ) → χ p ≠ 0) := by
  classical
  have hex (p : ℕ) : ∃ θ : Lattice d →+ ZMod p,
      (θ ≠ 0 → Obstruction X θ) ∧
      ((∃ ψ : Lattice d →+ ZMod p, Obstruction X ψ) → θ ≠ 0) := by
    by_cases hh : ∃ ψ : Lattice d →+ ZMod p, Obstruction X ψ
    · obtain ⟨θ, ht⟩ := hh
      exact ⟨θ, fun _ => ht, fun _ => ht.1⟩
    · exact ⟨0, fun h => (h rfl).elim, fun he => (hh he).elim⟩
  choose χ hχ using hex
  exact ⟨χ, hχ⟩

theorem parallel_coefficients (hv : v ≠ 0) (hdet : det v w = 0) :
    ∃ a : ℕ, 0 < a ∧ ∃ b : ℤ, (a : ℤ) • w = b • v := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  have he : ∃ c : ℤ, c ≠ 0 ∧ ∃ b : ℤ, c • w = b • v := by
    refine ⟨v i, hi, w i, ?_⟩
    funext j
    have hd : v i * w j - v j * w i = 0 := congrFun (congrFun hdet i) j
    rw [Pi.smul_apply, Pi.smul_apply, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id,
      sub_eq_zero.mp hd, mul_comm]
  obtain ⟨c, hc, d, hcd⟩ := he
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · exact ⟨(-c).toNat, by omega, -d, by
      rw [Int.toNat_of_nonneg (by omega), neg_smul, hcd, neg_smul]⟩
  · exact ⟨c.toNat, by omega, d, by rwa [Int.toNat_of_nonneg hpos.le]⟩

/-- Transfer transitivity along a rational line. If a prime factor cannot be
absorbed into the transitive translation, a finite obstruction forces that
factor to cancel on both sides. -/
theorem parallel_descent (h : Subshift X) (hzero : ¬Trans X 0)
    (havoid : ∀ p : ℕ, p.Prime → (∃ ψ : Lattice d →+ ZMod p, Obstruction X ψ) →
      ∃ θ : Lattice d →+ ZMod p, θ v ≠ 0)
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
    obtain ⟨q, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hbe
    rw [mul_smul, mul_smul] at he
    have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact ih c hlt hc hw q (smul_right_injective (Lattice d) hp' he)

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
  let D := {u : Lattice d | ∀ w, Trans X w → det u w ≠ 0}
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
      exact hl v hd (by funext i j; simp [det, mul_comm])
    push Not at hnot
    obtain ⟨w, hw, hd⟩ := hnot
    obtain ⟨a, ha, b, he⟩ := parallel_coefficients hne hd
    exact parallel_descent h hz (fun p hp hobs => ⟨χ p, hc p hp ((hχ p).2 hobs)⟩)
      a ha hw b he

end LatticeTransitivity
