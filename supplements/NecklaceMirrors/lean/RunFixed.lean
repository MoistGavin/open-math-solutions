import MirrorMarked
import RunPositive

/-!
# Positive compositions at a specified reflection

Choose singleton slots and one slot from each two-element orbit of i ↦ s-i.
The lengths on the latter slots have sum j before doubling. This gives a
bijection with a disjoint union of pairs of positive compositions, including
the degenerate case of an empty row.
-/

namespace Run

/-- Number of ways to write n as a sum of k positive parts, including the
unique empty sum at (0,0). -/
def C (n k : ℕ) : ℕ :=
  if k = 0 then (if n = 0 then 1 else 0)
  else if n = 0 then 0 else (n-1).choose (k-1)

theorem card_compositions (I : Type) [Fintype I] (n : ℕ) :
    Nat.card (Row I n) = C n (Fintype.card I) := by
  unfold C
  by_cases h : Fintype.card I = 0
  · let _ := Fintype.card_eq_zero_iff.mp h
    rw [if_pos h, Row.card_empty]
  rw [if_neg h]
  have hi := Nat.pos_of_ne_zero h
  let _ := Fintype.card_pos_iff.mp hi
  by_cases hn : n = 0
  · subst n
    rw [if_pos rfl, Row.card_zero]
  rw [if_neg hn, Row.card I _ hi (Nat.pos_of_ne_zero hn)]

variable {r a : ℕ} [NeZero r]

abbrev Single (s : ZMod r) := {i : ZMod r // s = i+i}
abbrev Twin (s : ZMod r) := {i : ZMod r // i.val < (s-i).val}

theorem single_card (s : ZMod r) :
    Fintype.card (Single s) = Mirror.fixedCount s := by
  have h : (∑ i : Single s, (1:ℕ)) = ∑ i : ZMod r, if s = i+i then 1 else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp) (fun _ => (1:ℕ))).symm
  simpa [Mirror.fixedCount] using h

theorem sum_orbits (s : ZMod r) (v : ZMod r → ℕ) (h : ∀ i, v (s-i) = v i) :
    2 * (∑ i : Twin s, v i.val) + (∑ i : Single s, v i.val) = ∑ i, v i := by
  let f := fun i : ZMod r => if i.val < (s-i).val then v i else 0
  have ht : (∑ i : Twin s, v i.val) = ∑ i, f i := by
    unfold f
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp) v).symm
  have hs : (∑ i : Single s, v i.val) = ∑ i, if s = i+i then v i else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun i => by simp) v).symm
  rw [ht, hs, two_mul]
  conv_lhs => lhs; rhs; rw [← (Equiv.subLeft s).sum_comp f]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (f i + f (s-i)) + _ = _
  unfold f
  rw [sub_sub_cancel, h, if_congr (Mirror.fixed_iff s i) rfl rfl]
  by_cases he : s-i = i
  · simp [he]
  · have hn : (s-i).val ≠ i.val := fun hv => he (ZMod.val_injective r hv)
    split_ifs <;> omega

theorem twin_card (s : ZMod r) :
    Fintype.card (Twin s) = (r - Mirror.fixedCount s) / 2 := by
  have h := sum_orbits s (fun _ => 1) (fun _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, ZMod.card,
    single_card] at h
  omega

def twin (s i : ZMod r) (h : ¬ s = i+i) : Twin s :=
  ⟨(Mirror.rep s i).val, by
    have hn := mt (Mirror.fixed_iff s i).mpr h
    have hnv : (s-i).val ≠ i.val := fun hv => hn (ZMod.val_injective r hv)
    unfold Mirror.rep
    split
    · change i.val < (s-i).val
      omega
    · change (s-i).val < (s-(s-i)).val
      rw [sub_sub_cancel]
      omega⟩

variable {s : ZMod r}

def join (x : Twin s → ℕ) (y : Single s → ℕ) (i : ZMod r) : ℕ :=
  if h : s = i+i then y ⟨i,h⟩ else x (twin s i h)

theorem join_symm (x : Twin s → ℕ) (y : Single s → ℕ) (i : ZMod r) :
    join x y (s-i) = join x y i := by
  by_cases hi : s = i+i
  · rw [(Mirror.fixed_iff s i).mp hi]
  unfold join
  rw [dif_neg hi, dif_neg (mt (Mirror.fixed_symm s i).mp hi)]
  exact congrArg x (Subtype.ext (congrArg (fun z : Mirror.Reps s => z.val) (Mirror.rep_symm s i)))

theorem join_twin (x : Twin s → ℕ) (y : Single s → ℕ) (i : Twin s) :
    join x y i.val = x i := by
  have hn : ¬ s = i.val + i.val := by
    intro hi
    have h := i.property
    rw [(Mirror.fixed_iff _ _).mp hi] at h
    omega
  rw [join, dif_neg hn]
  apply congrArg x
  apply Subtype.ext
  change (Mirror.rep s i.val).val = i.val
  rw [Mirror.rep, dif_pos i.property.le]

theorem join_single (x : Twin s → ℕ) (y : Single s → ℕ) (i : Single s) :
    join x y i.val = y i := by
  rw [join, dif_pos i.property]


abbrev OrbitRows (s : ZMod r) (a : ℕ) :=
  Σ j : Fin (a/2+1), Row (Twin s) j.val × Row (Single s) (a-2*j.val)

def assemble (p : OrbitRows s a) : Mirror.FixedRow s a := by
  let v := join p.2.1.len p.2.2.len
  have hv : ∀ i, v (s-i) = v i := join_symm _ _
  have hp (i : ZMod r) : 0 < v i := by
    unfold v join
    split
    · exact p.2.2.positive _
    · exact p.2.1.positive _
  have ht : ∑ i, v i = a := by
    rw [← sum_orbits s v hv]
    simp only [v, join_twin, join_single, p.2.1.total, p.2.2.total]
    have hj := p.1.isLt
    omega
  exact ⟨⟨v, hp, ht⟩, hv⟩

theorem assemble_injective : Function.Injective (assemble (s := s) (a := a)) := by
  rintro ⟨i,x,y⟩ ⟨j,x',y'⟩ h
  have he (u : ZMod r) : join x.len y.len u = join x'.len y'.len u :=
    congrArg (fun z : Mirror.FixedRow s a => z.val.len u) h
  have hx (u : Twin s) : x.len u = x'.len u := by
    simpa only [join_twin] using he u.val
  have hy (u : Single s) : y.len u = y'.len u := by
    simpa only [join_single] using he u.val
  have hij : i = j := by
    apply Fin.ext
    rw [← x.total, ← x'.total]
    exact Finset.sum_congr rfl fun u _ => hx u
  subst j
  exact congrArg (Sigma.mk i) (Prod.ext (Row.ext hx) (Row.ext hy))

theorem assemble_surjective : Function.Surjective (assemble (s := s) (a := a)) := by
  intro z
  let j := ∑ i : Twin s, z.val.len i.val
  have ht : 2*j + (∑ i : Single s, z.val.len i.val) = a :=
    (sum_orbits s _ z.property).trans z.val.total
  let x : Row (Twin s) j := ⟨fun i => z.val.len i.val, fun i => z.val.positive i.val, rfl⟩
  let y : Row (Single s) (a-2*j) :=
    ⟨fun i => z.val.len i.val, fun i => z.val.positive i.val, by omega⟩
  refine ⟨⟨⟨j,by omega⟩, x, y⟩, Subtype.ext (Row.ext fun i => ?_)⟩
  change join x.len y.len i = z.val.len i
  unfold join
  split
  · rfl
  · exact Mirror.rep_len z i

/-- Split a fixed row at the total length on one representative per pair. -/
noncomputable def orbitEquiv (s : ZMod r) (a : ℕ) :
    OrbitRows s a ≃ Mirror.FixedRow s a :=
  Equiv.ofBijective assemble ⟨assemble_injective, assemble_surjective⟩

/-- The composition convolution at parameter s. -/
def F (n : ℕ) (s : ZMod r) : ℕ :=
  ∑ j ∈ Finset.range (n/2+1),
    C j ((r-Mirror.fixedCount s)/2) * C (n-2*j) (Mirror.fixedCount s)

theorem card_fixed_row (s : ZMod r) (a : ℕ) : Nat.card (Mirror.FixedRow s a) = F a s := by
  rw [← Nat.card_congr (orbitEquiv s a), Nat.card_sigma]
  simp only [Nat.card_prod, card_compositions, twin_card, single_card]
  exact Fin.sum_univ_eq_sum_range
    (fun j => C j ((r-Mirror.fixedCount s)/2) * C (a-2*j) (Mirror.fixedCount s)) _

/-- Count indexed rows with an axis, using adjacent parameters for the two colors. -/
def S (a b r : ℕ) : ℕ :=
  if hr : r = 0 then 0 else
    let _ : NeZero r := ⟨hr⟩
    ∑ s : ZMod r, F a s * F b (s-1)

theorem card_marked_explicit (r a b : ℕ) [NeZero r] :
    Nat.card (Marked r a b) = S a b r := by
  rw [Mirror.marked_card, S, dif_neg (NeZero.ne r)]
  simp only [Mirror.PairAt, Nat.card_prod, card_fixed_row]

end Run
