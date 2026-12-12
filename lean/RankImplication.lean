/-
Intrinsic implication test. To force a nonzero v from a set S not
containing zero, S must meet its rational line. Only primes dividing
every coordinate of v can then prevent the implication.
-/
import RankClosure

set_option autoImplicit false
namespace LatticeTransitivity
open Set

variable {d : ℕ} {S : Set (Lattice d)} {v w : Lattice d} {p : ℕ}

/-- Every coordinate of v is a multiple of p. -/
def CommonDivisor (p : ℕ) (v : Lattice d) : Prop := ∀ i, (p : ℤ) ∣ v i

theorem CommonDivisor.kills (h : CommonDivisor p v) (θ : Lattice d →+ ZMod p) :
    θ v = 0 := by
  unfold CommonDivisor at h
  choose t ht using h
  have he : v = (p:ℤ) • t := by
    funext i
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] using ht i
  rw [he,map_zsmul,zsmul_eq_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]

/-- For a parallel witness w having nonzero character, vanishing at v
is equivalent to division of all its coordinates. -/
theorem kernel_on_line {θ : Lattice d →+ ZMod p} (hp : p.Prime)
    (h : det v w = 0) (hw : θ w ≠ 0) : θ v = 0 ↔ CommonDivisor p v := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨fun hv i => ?_,fun e => e.kills θ⟩
  have e : v i • w = w i • v := by
    funext j
    have hd : v i * w j - v j * w i = 0 := congrFun (congrFun h i) j
    rw [Pi.smul_apply,Pi.smul_apply,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,
      sub_eq_zero.mp hd,mul_comm]
  have eq := congrArg θ e
  rw [map_zsmul,map_zsmul,hv,smul_zero,zsmul_eq_mul] at eq
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ((mul_eq_zero.mp eq).resolve_right hw)

/-- One forbidden kernel gives a counterexample to an implication. -/
theorem kernel_witness (hn : (0:Lattice d) ∉ S) {θ : Lattice d →+ ZMod p}
    (hp : p.Prime) (hs : Separates S θ) (hv : θ v = 0) : v ∉ forced S := by
  classical
  let χ : Family d := Function.update (fun q => (0 : Lattice d →+ ZMod q)) p θ
  have he : χ p = θ := Function.update_self _ _ _
  let T := {z | Allowed ∅ χ z}
  have ht : Realizable T := (classification _).mpr (Or.inr ⟨∅,χ,rfl⟩)
  have sub : S ⊆ T := by
    intro w hw
    refine ⟨fun e => hn (e ▸ hw),by simp,?_⟩
    intro q _ hq
    by_cases h : q = p
    · subst q
      rw [he]
      exact hs.2 w hw
    · exact (hq (Function.update_of_ne h _ _)).elim
  intro h
  have h' := h _ ht sub
  exact h'.2.2 p hp (by rw [he];exact hs.1) (by rw [he];exact hv)

theorem forced_iff (S : Set (Lattice d)) (v : Lattice d) :
    v ∈ forced S ↔
      0 ∈ S ∨ (v ≠ 0 ∧ (∃ w ∈ S, det v w = 0) ∧
        ∀ p : ℕ, p.Prime → CommonDivisor p v →
          ∀ θ : Lattice d →+ ZMod p, ∃ w ∈ S, θ w = 0) := by
  by_cases hz : 0 ∈ S
  · simp [hz,forced_of_zero hz]
  rw [or_iff_right hz]
  constructor
  · intro hf
    obtain ⟨χ,hχ⟩ := complete_choice S
    have ha : Allowed (missing S) χ v := by
      rw [forced_by_choice hz hχ] at hf
      exact hf
    obtain ⟨w,hw,he⟩ := on_required_line ha.2.1
    refine ⟨ha.1,⟨w,hw,he⟩,?_⟩
    intro p hp hc θ
    by_contra! h
    have ht : θ ≠ 0 := fun e => h w hw (by rw [e];rfl)
    exact kernel_witness hz hp ⟨ht,h⟩ (hc.kills θ) hf
  · rintro ⟨hv,⟨w,hw,hpar⟩,ht⟩
    refine force_of_tests hv hw hpar ?_
    rintro p hp ⟨θ,hθ⟩
    refine ⟨θ,fun e => ?_⟩
    obtain ⟨z,hz',he⟩ := ht p hp ((kernel_on_line hp hpar (hθ.2 w hw)).mp e) θ
    exact hθ.2 z hz' he

/-- A simple inconsistency on three directions. Three prescribed
translations a, b and a+b together force 2a and 2b in every dimension. -/
theorem three_force_double (ha : v ∈ S) (hb : w ∈ S) (hab : v + w ∈ S) :
    (2:ℤ) • v ∈ forced S := by
  by_cases hz : 0 ∈ S
  · rw [forced_of_zero hz]
    exact mem_univ _
  refine force_of_tests (w:=v) ?_ ha ?_ ?_
  · intro e
    have he : v = 0 := smul_right_injective (Lattice d) (by decide : (2:ℤ) ≠ 0)
      (e.trans (smul_zero _).symm)
    exact hz (he ▸ ha)
  · funext i j
    simp only [det,Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Pi.zero_apply]
    ring
  rintro p hp ⟨θ,hθ⟩
  by_cases h2 : p = 2
  · subst p
    have hf : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x+y = 0 := by decide
    exact (hθ.2 _ hab (by rw [map_add];exact hf _ _ (hθ.2 _ ha) (hθ.2 _ hb))).elim
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨θ,?_⟩
  rw [map_zsmul,zsmul_eq_mul]
  apply mul_ne_zero _ (hθ.2 _ ha)
  intro he
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp he
  have hle := Nat.le_of_dvd (by decide : 0 < (2:ℤ).natAbs) (Int.natCast_dvd.mp hdiv)
  exact h2 (le_antisymm (by exact hle) hp.two_le)

end LatticeTransitivity
