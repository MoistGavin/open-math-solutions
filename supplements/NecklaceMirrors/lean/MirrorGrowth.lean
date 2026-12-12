import MirrorBase

/-! A positive composition with surplus grows at least twofold per scale.
This rules out all vanishing primitive counts except the alternating case,
using just the nonnegative divisor identity. -/

namespace Mirror

private def rect (u v : ℕ) : ℕ := Nat.choose (u+v) u

private theorem rect_mono {u v s t : ℕ} (hu : u ≤ s) (hv : v ≤ t) :
    rect u v ≤ rect s t := by
  unfold rect
  calc
    _ ≤ Nat.choose (u+t) u := Nat.choose_le_choose _ (Nat.add_le_add_left hv u)
    _ = Nat.choose (u+t) t := Nat.choose_symm_add
    _ ≤ Nat.choose (s+t) t := Nat.choose_le_choose _ (Nat.add_le_add_right hu t)
    _ = _ := Nat.choose_symm_add.symm

private theorem rect_double (u v : ℕ) : 2 * rect u v ≤ rect (u+1) (v+1) := by
  have hl := rect_mono (le_refl u) (Nat.le_succ v)
  have hr := rect_mono (Nat.le_succ u) (le_refl v)
  rw [two_mul]
  apply (Nat.add_le_add hl hr).trans_eq
  unfold rect
  rw [show u+1+(v+1) = u+(v+1)+1 by omega, Nat.choose_succ_succ,
    show u+1+v = u+(v+1) by omega]

private theorem comp_rect {n r : ℕ} (hr : 0 < r) (hn : r ≤ n) :
    comp n r = rect (r-1) (n-r) := by
  unfold comp rect
  rw [show r-1+(n-r) = n-1 by omega]

private theorem comp_scale {n r k : ℕ} (hr : 0 < r) (hn : r ≤ n) (hk : 0 < k) :
    comp (k*n) (k*r) ≤ comp ((k+1)*n) ((k+1)*r) ∧
    (r < n → 2 * comp (k*n) (k*r) ≤ comp ((k+1)*n) ((k+1)*r)) := by
  rw [comp_rect (Nat.mul_pos hk hr) (Nat.mul_le_mul_left k hn),
    comp_rect (Nat.mul_pos (Nat.succ_pos k) hr) (Nat.mul_le_mul_left (k+1) hn),
    Nat.succ_mul, Nat.succ_mul]
  constructor
  · apply rect_mono <;> omega
  · intro h
    have hp := Nat.mul_pos hk hr
    have hm := Nat.mul_le_mul_left k hn
    exact (rect_double _ _).trans (rect_mono (by omega) (by omega))

theorem tuple_scale (x : Ray) (hs : x.r < x.a ∨ x.r < x.b) {k : ℕ} (hk : 0 < k) :
    2 * x.eval tuples k ≤ x.eval tuples (k+1) := by
  obtain ⟨ma,da⟩ := comp_scale x.pos x.le_a hk
  obtain ⟨mb,db⟩ := comp_scale x.pos x.le_b hk
  unfold Ray.eval tuples
  rcases hs with a | b
  · rw [← mul_assoc]
    exact Nat.mul_le_mul (da a) mb
  · rw [mul_left_comm]
    exact Nat.mul_le_mul ma (db b)

theorem tuple_pos (x : Ray) (k : ℕ) : 0 < x.eval tuples k := by
  apply Nat.mul_pos
  · exact Nat.choose_pos (Nat.sub_le_sub_right (Nat.mul_le_mul_left k x.le_a) 1)
  · exact Nat.choose_pos (Nat.sub_le_sub_right (Nat.mul_le_mul_left k x.le_b) 1)

variable {c : Counts}

theorem rooted_bound (laws : Laws c) (x : Ray) {k : ℕ} (hk : 0 < k) :
    x.eval c.rooted k ≤ x.eval tuples k := by
  rw [← laws.root x k hk]
  exact Finset.single_le_sum (f := x.eval c.rooted) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self k hk.ne')

theorem strict_root_sum (laws : Laws c) (x : Ray) (hs : x.r < x.a ∨ x.r < x.b)
    {k : ℕ} (hk : 0 < k) :
    ∑ d ∈ Finset.range k, x.eval c.rooted d < x.eval tuples k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases he : k = 0
    · subst k
      simpa [Ray.eval, Counts.rooted] using tuple_pos x 1
    have hp : 0 < k := by omega
    have h1 := ih hp
    have h2 := rooted_bound laws x hp
    have h3 := tuple_scale x hs hp
    omega

theorem rooted_pos (laws : Laws c) (x : Ray) (hs : x.r < x.a ∨ x.r < x.b)
    {k : ℕ} (hk : 0 < k) : 0 < x.eval c.rooted k := by
  have h1 := strict_root_sum laws x hs hk
  have h2 : k.divisors.erase k ⊆ Finset.range k := by
    intro d hd
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hd
    exact Finset.mem_range.mpr (lt_of_le_of_ne
      (Nat.le_of_dvd hk (Nat.dvd_of_mem_divisors hm)) hne)
  have h3 := Finset.sum_le_sum_of_subset (f := x.eval c.rooted) h2
  have h4 := laws.root x k hk
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors_self k hk.ne')] at h4
  omega

theorem one_run (laws : Laws c) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    c.M a b 1 = 1 := by
  let x : Ray := ⟨a, b, 1, by decide, ha, hb, by simp⟩
  simpa [Ray.eval, Counts.rooted, x, tuples, comp] using laws.root x 1 (by decide)

theorem alternating_zero (laws : Laws c) {r : ℕ} (hr : 1 < r) :
    c.M r r r = 0 := by
  let x : Ray := ⟨1, 1, 1, by decide, le_rfl, le_rfl, by simp⟩
  have h : 0 < r := by omega
  have ht := laws.root x r h
  rw [← Finset.sum_erase_add _ _ (Nat.mem_divisors_self r h.ne')] at ht
  have hmem : 1 ∈ r.divisors.erase r :=
    Finset.mem_erase.mpr ⟨hr.ne, Nat.one_mem_divisors.mpr h.ne'⟩
  have hle := Finset.single_le_sum (f := x.eval c.rooted)
    (fun _ _ => Nat.zero_le _) hmem
  have hu : x.eval c.rooted 1 = 1 := by
    simpa [x, Ray.eval, Counts.rooted] using one_run laws (a := 1) (b := 1) le_rfl le_rfl
  have hv : x.eval tuples r = 1 := by simp [x, Ray.eval, tuples, comp]
  have hz : x.eval c.rooted r = 0 := by omega
  simpa [x, Ray.eval, Counts.rooted, h.ne'] using hz

theorem total_zero_iff (laws : Laws c) {a b r : ℕ} (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) :
    c.M a b r = 0 ↔ a = r ∧ b = r ∧ 1 < r := by
  constructor
  · intro hz
    have hg : 1 < r := by
      by_contra h
      have he : r = 1 := by omega
      subst r
      rw [one_run laws ha hb] at hz
      omega
    refine ⟨?_, ?_, hg⟩ <;>
      obtain ⟨x, k, hk, rfl, rfl, rfl⟩ := normalize hr ha hb
    · by_contra h
      have hs : x.r < x.a := lt_of_le_of_ne x.le_a (fun he => h (by rw [he]))
      have hp := rooted_pos laws x (.inl hs) hk
      simp [Ray.eval, Counts.rooted, hz] at hp
    · by_contra h
      have hs : x.r < x.b := lt_of_le_of_ne x.le_b (fun he => h (by rw [he]))
      have hp := rooted_pos laws x (.inr hs) hk
      simp [Ray.eval, Counts.rooted, hz] at hp
  · rintro ⟨rfl, rfl, h⟩
    exact alternating_zero laws h

end Mirror
