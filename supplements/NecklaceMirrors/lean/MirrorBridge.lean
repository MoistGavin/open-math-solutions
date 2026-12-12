import MirrorMarked
import MirrorClassification
import RunRoots

/-! Compare the two unrestricted sums of reflection weights, one indexed by
reflection and the other indexed by primitive root. -/

namespace Mirror

noncomputable def markedTotal (r a b : ℕ) [NeZero r] : ℤ :=
  Run.finiteSum (fun z : Run.Marked r a b => weight z.val.1 z.val.2)

theorem folded_double_total {a b r A B R : ℕ} [NeZero R]
    (hr : 0 < r) (ha : r ≤ a) (hb : r ≤ b) (e : R = 2*r) (ea : A = 2*a) (eb : B = 2*b) :
    markedTotal R A B = (R : ℤ) * ((foldedBead a b r : ℤ) - foldedGap a b r) := by
  subst R A B
  let _ := Fintype.ofFinite (Run.Marked (2*r) (2*a) (2*b))
  rw [markedTotal, Run.finiteSum_eq, folded_difference hr ha hb,
    double_weight _ _ _ (by omega) (hr.trans_le ha) (hr.trans_le hb),
    Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem off_even (x : Ray) (h : x.a % 2 = x.b % 2) :
    x.r % 2 = 1 ∨ x.a % 2 = 1 := by
  by_contra hnot
  have ea : 2 ∣ x.a := Nat.dvd_of_mod_eq_zero (by omega)
  have eb : 2 ∣ x.b := Nat.dvd_of_mod_eq_zero (by omega)
  have er : 2 ∣ x.r := Nat.dvd_of_mod_eq_zero (by omega)
  have he := Nat.dvd_gcd ea (Nat.dvd_gcd eb er)
  rw [x.coprime] at he
  omega

theorem folded_odd_total (x : Ray) (k : ℕ) [NeZero x.r] [NeZero k] (hk : k%2 = 1)
    (h : x.a%2 = x.b%2) :
    (∑ d ∈ k.divisors, x.eval Run.L d) = x.eval foldedOdd k ∧
    markedTotal (k*x.r) (k*x.a) (k*x.b) =
      2 * (↑(k*x.r) : ℤ) * (score x.a * Int.ofNat (x.eval foldedOdd k)) := by
  let _ := Fintype.ofFinite (Run.Marked (k*x.r) (k*x.a) (k*x.b))
  have hp := NeZero.pos k
  have h1 : (k*x.a)%2 = (k*x.b)%2 := by rw [odd_mul_mod hk, odd_mul_mod hk, h]
  have h2 : (k*x.r)%2 = 1 ∨ (k*x.a)%2 = 1 := by
    rw [odd_mul_mod hk, odd_mul_mod hk]
    exact off_even x h
  obtain ⟨hc,hw⟩ := odd_marked (k*x.r) (k*x.a) (k*x.b)
    (Nat.mul_pos hp (x.pos.trans_le x.le_a)) (Nat.mul_pos hp (x.pos.trans_le x.le_b)) h1 h2
  rw [Run.marked_roots x.a x.b x.r k x.coprime] at hc
  refine ⟨Nat.mul_left_cancel (Nat.mul_pos hp x.pos) hc, ?_⟩
  have hs : score (k*x.a) = score x.a := by simp only [score, odd_mul_mod hk]
  rw [markedTotal, Run.finiteSum_eq, hw, hs, Int.ofNat_eq_natCast]
  unfold Ray.eval
  ring

/-- It remains only to identify the unrestricted signed count via primitive
roots. The analogous unsigned identities are proved in RunRoots. -/
theorem laws_of_weighted_roots (c : Counts) (hM : c.M = Run.M) (hL : c.L = Run.L)
    (weighted : ∀ (x : Ray) (k : ℕ) [NeZero x.r] [NeZero k],
      markedTotal (k*x.r) (k*x.a) (k*x.b) =
        2 * (↑(k*x.r) : ℤ) * (∑ d ∈ k.divisors, x.eval c.delta d)) :
    Laws c where
  subset a b r _ _ _ := by rw [hL, hM]; exact Run.L_le_M a b r
  root x k hk := by
    unfold Ray.eval Counts.rooted
    rw [hM]
    exact Run.primitive_roots x.a x.b x.r k x.pos x.le_a x.le_b x.coprime hk
  doubleFold x k hk := by
    let _ : NeZero x.r := ⟨x.pos.ne'⟩
    let _ : NeZero k := ⟨hk.ne'⟩
    have hf := folded_double_total (Nat.mul_pos hk x.pos)
      (Nat.mul_le_mul_left k x.le_a) (Nat.mul_le_mul_left k x.le_b)
      (Nat.mul_assoc 2 k x.r) (Nat.mul_assoc 2 k x.a) (Nat.mul_assoc 2 k x.b)
    rw [weighted x (2*k), mul_comm 2 (↑(2*k*x.r) : ℤ), mul_assoc] at hf
    have hn : (↑(2*k*x.r) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    exact mul_left_cancel₀ hn hf
  oddFold x k hk hab := by
    let _ : NeZero x.r := ⟨x.pos.ne'⟩
    let _ : NeZero k := ⟨by omega⟩
    obtain ⟨hl,hd⟩ := folded_odd_total x k hk hab
    rw [weighted] at hd
    have hn : 2 * (↑(k*x.r) : ℤ) ≠ 0 :=
      mul_ne_zero (by decide) (Nat.cast_ne_zero.mpr (NeZero.ne _))
    rw [hL]
    exact ⟨hl, mul_left_cancel₀ hn hd⟩

end Mirror
