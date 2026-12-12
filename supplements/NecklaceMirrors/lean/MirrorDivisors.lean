import MirrorBase

/-! Restrict divisor inversion to any collection closed under taking divisors.
The identity for the divisors of 2k is the only reindexing needed for halving. -/

namespace Mirror

theorem divisor_injective (f g : ℕ → ℤ) (p : ℕ → Prop)
    (closed : ∀ m n, m ∣ n → p n → p m)
    (sums : ∀ n, 0 < n → p n → ∑ d ∈ n.divisors, f d = ∑ d ∈ n.divisors, g d)
    (n : ℕ) (hn : 0 < n) (hp : p n) : f n = g n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have he := sums n hn hp
    have hs := Nat.mem_divisors_self n hn.ne'
    rw [← Finset.sum_erase_add _ _ hs, ← Finset.sum_erase_add _ g hs] at he
    have eq : ∑ d ∈ n.divisors.erase n, f d = ∑ d ∈ n.divisors.erase n, g d := by
      refine Finset.sum_congr rfl fun d hd => ?_
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
      have dvd := Nat.dvd_of_mem_divisors hmem
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hn dvd) hne)
        (Nat.pos_of_mem_divisors hmem) (closed d n dvd hp)
    rw [eq] at he
    exact add_left_cancel he

theorem odd_closed (d k : ℕ) (h : d ∣ k) (hk : k % 2 = 1) : d % 2 = 1 :=
  Nat.two_dvd_ne_zero.mp fun hd => Nat.two_dvd_ne_zero.mpr hk (hd.trans h)

theorem odd_mul_mod {k : ℕ} (hk : k % 2 = 1) (a : ℕ) :
    (k*a) % 2 = a % 2 := by
  rw [Nat.mul_mod, hk, one_mul, Nat.mod_mod]

theorem doubled_divisors (f : ℕ → ℤ) (k : ℕ) (hk : 0 < k) :
    (∑ d ∈ (2*k).divisors, f d) =
      ∑ d ∈ k.divisors, (f (2*d) + if d % 2 = 1 then f d else 0) := by
  have he : (∑ d ∈ (2*k).divisors with ¬d % 2 = 1, f d) =
      ∑ d ∈ k.divisors, f (2*d) := by
    symm
    refine Finset.sum_bij (fun d _ => 2*d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors hd), by omega⟩, by omega⟩
    · intro d _ e _ heq
      omega
    · intro d hd
      obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hd
      obtain ⟨e, rfl⟩ := Nat.dvd_of_mod_eq_zero (Nat.mod_two_ne_one.mp ho)
      exact ⟨e, Nat.mem_divisors.mpr
        ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
          (Nat.dvd_of_mem_divisors hm), hk.ne'⟩, rfl⟩
  have ho : ((2*k).divisors.filter fun d => d % 2 = 1) =
      k.divisors.filter (fun d => d % 2 = 1) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, odd⟩
      have cop := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)
      exact ⟨⟨cop.dvd_of_dvd_mul_left hd, hk.ne'⟩, odd⟩
    · rintro ⟨⟨hd, _⟩, odd⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, odd⟩
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => d % 2 = 1),
    he, ho, Finset.sum_filter, Finset.sum_add_distrib, add_comm]

/-- General halving principle. The odd part corrects the ordinary divisor sum. -/
theorem halve_divisor_sums (f g : ℕ → ℤ)
    (h : ∀ k, 0 < k → (∑ d ∈ (2*k).divisors, f d) = ∑ d ∈ k.divisors, g d)
    (k : ℕ) (hk : 0 < k) :
    f (2*k) = g k - (if k % 2 = 1 then f k else 0) := by
  apply eq_sub_iff_add_eq.mpr
  refine divisor_injective (fun d => f (2*d) + if d % 2 = 1 then f d else 0)
    g (fun _ => True) (fun _ _ _ _ => trivial) ?_ k hk trivial
  intro n hn _
  rw [← doubled_divisors f n hn, h n hn]

end Mirror
