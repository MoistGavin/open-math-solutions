import RunLift
import Mathlib.NumberTheory.Divisors

/-!
# The unique primitive period

The least positive common translation period divides all other periods.
It comes from a tuple with integral parameters since the total of each row
is divisible by the number of repeated blocks.
-/

namespace Run

variable {r a b : ℕ} [NeZero r]

theorem stable_size (p : Runs r a b) : Stable p r := by
  rw [ZMod.natCast_self]
  exact stable_zero _

private theorem exists_period (p : Runs r a b) : ∃ n : ℕ, 0 < n ∧ Stable p n :=
  ⟨r, NeZero.pos r, stable_size p⟩

open scoped Classical in
noncomputable def period (p : Runs r a b) : ℕ := Nat.find (exists_period p)

theorem period_pos (p : Runs r a b) : 0 < period p := by
  classical
  exact (Nat.find_spec (exists_period p)).1

theorem stable_period (p : Runs r a b) : Stable p (period p) := by
  classical
  exact (Nat.find_spec (exists_period p)).2

theorem period_min (p : Runs r a b) {n : ℕ} (hn : 0 < n) (hs : Stable p n) :
    period p ≤ n := by
  classical
  exact Nat.find_min' (exists_period p) ⟨hn,hs⟩

theorem stable_multiple {p : Runs r a b} (m : ℕ) (h : Stable p m) (k : ℕ) :
    Stable p (↑(m*k : ℕ)) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.cast_zero]
    exact stable_zero p
  | succ k ih =>
    rw [Nat.mul_succ, Nat.cast_add]
    exact stable_add ih h

theorem period_dvd_iff (p : Runs r a b) (n : ℕ) :
    period p ∣ n ↔ Stable p n := by
  constructor
  · rintro ⟨k,rfl⟩
    exact stable_multiple _ (stable_period p) k
  · intro hs
    let m := period p
    have he : (↑(n % m) : ZMod r) = (n : ZMod r) - ↑(m * (n/m) : ℕ) := by
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, Nat.mod_add_div]
    have hr : Stable p (↑(n % m : ℕ)) := by
      rw [he]
      exact stable_sub hs (stable_multiple m (stable_period p) _)
    apply Nat.dvd_of_mod_eq_zero
    by_contra hn
    exact (Nat.not_le.mpr (Nat.mod_lt n (period_pos p)))
      (period_min p (Nat.pos_of_ne_zero hn) hr)

theorem period_dvd_size (p : Runs r a b) : period p ∣ r :=
  (period_dvd_iff _ _).mpr (stable_size _)

theorem period_eq_iff (p : Runs r a b) : period p = r ↔ Primitive p := by
  constructor
  · intro he t ht
    have hd : period p ∣ t.val := (period_dvd_iff p t.val).mpr (by
      rw [ZMod.natCast_zmod_val]
      exact ht)
    rw [he] at hd
    exact (ZMod.natCast_zmod_val t).symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd)
  · intro hp
    exact Nat.dvd_antisymm (period_dvd_size p)
      ((ZMod.natCast_eq_zero_iff _ _).mp (hp _ (stable_period p)))

theorem period_repeat (d : ℕ) [NeZero d] (p : Runs r a b) :
    period (repeatRuns d p) = period p := by
  apply Nat.dvd_antisymm
  · rw [period_dvd_iff, stable_repeat_iff, map_natCast]
    exact stable_period _
  · rw [period_dvd_iff]
    have h := stable_period (repeatRuns d p)
    rw [stable_repeat_iff, map_natCast] at h
    exact h

private theorem divides_of_stable (p : Runs r a b) (d m : ℕ) [NeZero d] [NeZero m]
    (he : r = d*m) (hs : Stable p m) : d ∣ a ∧ d ∣ b := by
  subst r
  exact stable_divides d m p hs

/-- The number of repetitions divides all three parameters. -/
theorem repeats_common (p : Runs r a b) :
    ∃ d : ℕ, 0 < d ∧ r = d * period p ∧ d ∣ a ∧ d ∣ b := by
  obtain ⟨d, hd⟩ := period_dvd_size p
  have h : r = d * period p := hd.trans (Nat.mul_comm _ _)
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, Nat.zero_mul] at h
    exact NeZero.ne r h)
  let _ : NeZero d := ⟨hdpos.ne'⟩
  let _ : NeZero (period p) := ⟨(period_pos p).ne'⟩
  exact ⟨d,hdpos,h,divides_of_stable p d (period p) h (stable_period p)⟩

/-- On a primitive ray (a,b,r), roots at scale k occur exactly at divisor
scales. This direction locates the divisor of a given tuple. -/
theorem period_divisor {k : ℕ} [NeZero k] (hg : Nat.gcd a (Nat.gcd b r) = 1)
    (p : Runs (k*r) (k*a) (k*b)) :
    ∃ i ∈ k.divisors, period p = i*r := by
  obtain ⟨d, hd, he, ha, hb⟩ := repeats_common p
  have hr : d ∣ k*r := ⟨period p, he⟩
  have hk := Nat.dvd_gcd ha (Nat.dvd_gcd hb hr)
  rw [Nat.gcd_mul_left, Nat.gcd_mul_left, hg, Nat.mul_one] at hk
  obtain ⟨i, hi⟩ := hk
  refine ⟨i,Nat.mem_divisors.mpr ⟨⟨d,hi.trans (Nat.mul_comm _ _)⟩,NeZero.ne k⟩,?_⟩
  apply Nat.mul_left_cancel hd
  rw [← he, ← Nat.mul_assoc, ← hi]

/-- Uniqueness uses that the base run count is positive. -/
theorem period_scale_iff {k : ℕ} [NeZero k] (hg : Nat.gcd a (Nat.gcd b r) = 1)
    (p : Runs (k*r) (k*a) (k*b)) (i : ℕ) :
    period p / r = i ↔ period p = i*r := by
  obtain ⟨j, _, hj⟩ := period_divisor hg p
  rw [hj, Nat.mul_div_cancel _ (NeZero.pos r)]
  exact ⟨fun h => congrArg (fun u => u*r) h, Nat.mul_right_cancel (NeZero.pos r)⟩

/-- Sum over a finite type without committing to a particular enumeration. -/
noncomputable def finiteSum {X S : Type} [Finite X] [AddCommMonoid S] (f : X → S) : S :=
  let _ : Fintype X := Fintype.ofFinite X
  ∑ x, f x

theorem finiteSum_eq {X S : Type} [Fintype X] [AddCommMonoid S] (f : X → S) :
    finiteSum f = ∑ x, f x := by
  unfold finiteSum
  exact congrArg (fun i : Fintype X => @Finset.sum X S _ (@Finset.univ _ i) f)
    (Subsingleton.elim _ _)

theorem finiteSum_one (X : Type) [Finite X] :
    finiteSum (fun _ : X => (1 : ℕ)) = Nat.card X := by
  let _ := Fintype.ofFinite X
  rw [finiteSum_eq, Nat.card_eq_fintype_card]
  simp

theorem finiteSum_comp {X Y S : Type} [Finite X] [Finite Y] [AddCommMonoid S]
    (e : X ≃ Y) (f : Y → S) : finiteSum (fun x => f (e x)) = finiteSum f := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [finiteSum_eq, finiteSum_eq]
  exact e.sum_comp f

/-- A partition by the least period, with an arbitrary weight. The projection
can forget additional marks carried by the objects being counted. -/
theorem period_partition {k : ℕ} [NeZero k] (hg : Nat.gcd a (Nat.gcd b r) = 1)
    {X S : Type} [Finite X] [AddCommMonoid S] (proj : X → Runs (k*r) (k*a) (k*b))
    (f : X → S) :
    finiteSum f = ∑ i ∈ k.divisors,
      finiteSum (fun y : {x : X // period (proj x) = i*r} => f y.val) := by
  classical
  let _ := Fintype.ofFinite X
  have hmem (x : X) (_ : x ∈ Finset.univ) : period (proj x) / r ∈ k.divisors := by
    obtain ⟨i, hi, he⟩ := period_divisor hg (proj x)
    rw [(period_scale_iff hg _ _).mpr he]
    exact hi
  rw [finiteSum_eq, ← Finset.sum_fiberwise_of_maps_to hmem f]
  apply Finset.sum_congr rfl
  intro i _
  let _ := Fintype.ofFinite {x : X // period (proj x) = i*r}
  rw [finiteSum_eq]
  exact Finset.sum_subtype _ (fun x => by simp only [Finset.mem_filter, Finset.mem_univ,
    true_and, period_scale_iff hg]) f

end Run
