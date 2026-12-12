/-
The inverse problem for stacked diamond. The counts at a single site
determine an unordered pair of sign counts on each side at every depth.
Signs can be reversed independently after each return to equal counts.
-/
import DiamondSites

set_option autoImplicit false
namespace DiamondNet

def Observed (g h : Stack) (N : ℕ) : Prop :=
  ∀ n ≤ N, coord g n = coord h n

def SameProducts (s t : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ k ≤ m, cross s k = cross t k

variable {g h : Stack} {N m : ℕ} {s t : ℕ → Bool}

theorem Observed.products (r : Observed g h N) (k : ℕ) :
    (2*k ≤ N → cross g.up k = cross h.up k) ∧
    (2*k ≤ N+1 → cross g.dn k = cross h.dn k) := by
  induction k with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ j ih =>
    have down (e : 2*(j+1) ≤ N+1) : cross g.dn (j+1) = cross h.dn (j+1) := by
      have q := r (2*j+1) (by omega)
      rw [coord_odd,coord_odd,ih.1 (by omega)] at q
      omega
    refine ⟨fun e => ?_,down⟩
    have q := r (2*(j+1)) e
    rw [coord_even g (by omega),coord_even h (by omega),down (by omega)] at q
    omega

theorem observations_iff :
    Observed g h N ↔
      SameProducts g.up h.up (N/2) ∧ SameProducts g.dn h.dn ((N+1)/2) := by
  constructor
  · exact fun r => ⟨fun k hk => (r.products k).1 (by omega),
      fun k hk => (r.products k).2 (by omega)⟩
  · rintro ⟨u,d⟩ n hn
    rw [coordination, coordination, formula, formula]
    simp only [u (n/2) (by omega), d (n/2) (by omega)]
    by_cases e : n%2 = 0
    · simp [e]
    · simp [e,d (n/2+1) (by omega)]

/-- A cut after i transitions is balanced when the two signs occur equally often. -/
def balancedAt (s : ℕ → Bool) (i : ℕ) : Prop :=
  (span s i).1 = (span s i).2

/-- On any interval with no balanced cut, keep or reverse all signs together. -/
def Excursions (s t : ℕ → Bool) (m : ℕ) : Prop :=
  ∀ i, i+1 < m → ¬ balancedAt s (i+1) →
    (s i == t i) = (s (i+1) == t (i+1))

private def aligned (s t : ℕ → Bool) (i : ℕ) : Prop :=
  (span s i) = if s i == t i then span t i else (span t i).swap

private theorem aligned_of_step {i : ℕ} (h₁ : cross s i = cross t i)
    (h₂ : cross s (i+1) = cross t (i+1)) : aligned s t i := by
  have su := span_sum s i
  have tu := span_sum t i
  cases e : s i <;> cases f : t i <;>
    simp [aligned, cross, span, grow, e, f, Nat.add_mul, Nat.mul_add] at h₁ h₂ ⊢ <;>
    apply Prod.ext <;> (try simp only [Prod.fst_swap,Prod.snd_swap]) <;> omega

private theorem aligned_after {i : ℕ} (h : aligned s t i) :
    span s (i+1) = if s i == t i then span t (i+1) else (span t (i+1)).swap := by
  cases e : s i <;> cases f : t i <;>
    simp [aligned,span,grow,e,f] at h ⊢ <;> simp [h]

theorem SameProducts.excursions (p : SameProducts s t m) : Excursions s t m := by
  intro i hi hb
  have a := aligned_after (aligned_of_step (p i (by omega)) (p (i+1) (by omega)))
  have b := aligned_of_step (p (i+1) (by omega)) (p (i+2) hi)
  unfold aligned at b
  cases e : (s i == t i) <;> cases f : (s (i+1) == t (i+1)) <;>
    simp [e,f] at a b ⊢
  all_goals
    exfalso
    apply hb
    have x := congrArg Prod.fst a
    have y := congrArg Prod.snd a
    have z := congrArg Prod.fst b
    have w := congrArg Prod.snd b
    simp only [Prod.fst_swap,Prod.snd_swap] at x y z w
    unfold balancedAt
    omega

private theorem aligned_of_excursions (p : Excursions s t m) (i : ℕ) (hi : i<m) :
    aligned s t i := by
  induction i with
  | zero =>
    unfold aligned
    split <;> rfl
  | succ j ih =>
    have a := aligned_after (ih (by omega))
    unfold aligned
    by_cases b : balancedAt s (j+1)
    · have f : (span s (j+1)).swap = span s (j+1) := by
        unfold balancedAt at b
        exact Prod.ext b.symm b
      split at a
      · split
        · exact a
        · exact f.symm.trans (congrArg Prod.swap a)
      · split
        · simpa using f.symm.trans (congrArg Prod.swap a)
        · exact a
    · rwa [← p j hi b]

theorem products_iff_excursions :
    SameProducts s t m ↔ Excursions s t m := by
  refine ⟨SameProducts.excursions, fun r k hk => ?_⟩
  cases k with
  | zero => rfl
  | succ j =>
    have a := aligned_after (aligned_of_excursions r j hk)
    rw [cross,cross,a]
    split <;> simp [Nat.mul_comm]

/-- A complete finite-radius inverse criterion, valid for every stacking. -/
theorem profile_iff :
    Observed g h N ↔
      Excursions g.up h.up (N/2) ∧ Excursions g.dn h.dn ((N+1)/2) := by
  rw [observations_iff,products_iff_excursions,products_iff_excursions]

end DiamondNet
