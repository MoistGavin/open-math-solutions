/-
Equivalence between boundary records and sets of edges. Every incidence
is counted explicitly, so the encoding imposes no extra tiling conditions.
-/
import DimerCoordinates

set_option autoImplicit false
namespace DiagonalDimers.Square
open Finset

def de (i x : ℕ) : Edge := ((i+1,x),(i+1,x+1))
def ge (i : ℕ) (a : ℕ × ℕ) : Edge := ((i,a.1),(i+1,a.2))

@[simp] theorem de_eq {i j x y : ℕ} : de i x = de j y ↔ i = j ∧ x = y := by
  simp [de]

@[simp] theorem ge_eq {i j : ℕ} {a b : ℕ × ℕ} : ge i a = ge j b ↔ i = j ∧ a = b := by
  simp [ge, Prod.ext_iff, and_assoc]
  tauto

@[simp] theorem de_ne_ge (i j x : ℕ) (a : ℕ × ℕ) : de i x ≠ ge j a := by
  intro h
  simp only [de, ge, Prod.mk.injEq] at h
  omega

@[simp] theorem ge_ne_de (i j x : ℕ) (a : ℕ × ℕ) : ge j a ≠ de i x :=
  (de_ne_ge _ _ _ _).symm

def edges (p : Placement) : Set Edge :=
  {e | (∃ i x, p.diag i (x+1) = 1 ∧ de i x = e) ∨
       (∃ i a, a ∈ p.grid i ∧ ge i a = e)}

@[simp] theorem de_mem (p : Placement) (i x : ℕ) :
    de i x ∈ edges p ↔ p.diag i (x+1) = 1 := by
  simp [edges]

@[simp] theorem ge_mem (p : Placement) (i : ℕ) (a : ℕ × ℕ) :
    ge i a ∈ edges p ↔ a ∈ p.grid i := by
  rcases a with ⟨u,v⟩
  simp [edges]

/-- Well-formed indicators, before imposing exact cell coverage. -/
structure Regular (n : ℕ) (p : Placement) : Prop where
  valid : Valid n p.grid
  base : ∀ i, p.diag i 0 = 0
  binary : ∀ i x, p.diag i x ≤ 1
  inside : ∀ i x, p.diag i (x+1) = 1 → x+1 < width n (i+1)

variable {n : ℕ} {p : Placement}

theorem regular_of_perfect (h : Perfect n p) : Regular n p := by
  refine ⟨h.1, fun i => (h.2 i).1, ?_, ?_⟩
  · intro i x
    have a := (h.2 i).2 x
    split_ifs at a <;> omega
  · intro i x hx
    by_contra! hge
    have := Fits.stop (h.2 i) hge
    omega

theorem Regular.legal (h : Regular n p) : ∀ e ∈ edges p, along n e := by
  rintro _ (⟨i,x,hx,rfl⟩ | ⟨i,a,ha,rfl⟩)
  · have := h.inside i x hx
    exact ⟨by simpa [inLines, de] using (show x < width n (i+1) by omega),
      this, Or.inl ⟨rfl,rfl⟩⟩
  · have := h.valid i a ha
    exact ⟨this.1,this.2.1,Or.inr ⟨rfl,this⟩⟩

/-- An edge set determines its records, even before counting vertices. -/
theorem records_unique {p q : Placement} (hp : Regular n p) (hq : Regular n q)
    (h : edges p = edges q) : p = q := by
  apply Placement.ext
  · funext i
    ext a
    rw [← ge_mem, ← ge_mem, h]
  · funext i x
    cases x with
    | zero => rw [hp.base, hq.base]
    | succ x =>
      have m : p.diag i (x+1) = 1 ↔ q.diag i (x+1) = 1 := by
        rw [← de_mem, ← de_mem, h]
      have := hp.binary i (x+1)
      have := hq.binary i (x+1)
      omega

def opt (a : ℕ) (e : Edge) : Finset Edge := if a = 1 then {e} else ∅

@[simp] theorem mem_opt {e z : Edge} {a : ℕ} : z ∈ opt a e ↔ a = 1 ∧ z = e := by
  unfold opt
  split_ifs <;> simp_all

theorem card_opt {a : ℕ} (ha : a ≤ 1) (e : Edge) : (opt a e).card = a := by
  interval_cases a <;> simp [opt]

def fromLeft (p : Placement) (i x : ℕ) :=
  ({a ∈ p.grid i | a.2 = x}).image (ge i)

def fromRight (p : Placement) (i x : ℕ) :=
  ({a ∈ p.grid (i+1) | a.1 = x}).image (ge (i+1))

def around (p : Placement) (i x : ℕ) :=
  (opt (p.diag i x) (de i (x-1)) ∪ opt (p.diag i (x+1)) (de i x)) ∪
  (fromLeft p i x ∪ fromRight p i x)

theorem Regular.around_card (h : Regular n p) (i x : ℕ) :
    (around p i x).card = p.diag i x + p.diag i (x+1) + holes (p.grid i) (p.grid (i+1)) x := by
  have hd : Disjoint (opt (p.diag i x) (de i (x-1))) (opt (p.diag i (x+1)) (de i x)) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨he,rfl⟩ := mem_opt.mp he
    have := de_eq.mp (mem_opt.mp he').2
    have := h.base i
    by_cases hx : x = 0
    · subst x; omega
    · omega
  have hg : Disjoint (fromLeft p i x) (fromRight p i x) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    obtain ⟨b,_,m⟩ := mem_image.mp he'
    have := ge_eq.mp m
    omega
  have ha (t v j : ℕ) (s : Boundary) :
      Disjoint (opt t (de i v)) (s.image (ge j)) := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨_,rfl⟩ := mem_opt.mp he
    obtain ⟨a,_,m⟩ := mem_image.mp he'
    exact ge_ne_de _ _ _ _ m
  have hdg : Disjoint (opt (p.diag i x) (de i (x-1)) ∪ opt (p.diag i (x+1)) (de i x))
      (fromLeft p i x ∪ fromRight p i x) := by
    simp only [disjoint_union_left, disjoint_union_right, fromLeft, fromRight, ha, and_self]
  have gi (k : ℕ) : Function.Injective (ge k) := fun _ _ he => (ge_eq.mp he).2
  rw [around, card_union_of_disjoint hdg, card_union_of_disjoint hd, card_union_of_disjoint hg,
    card_opt (h.binary i x), card_opt (h.binary i (x+1)), fromLeft, fromRight,
    card_image_of_injective _ (gi _), card_image_of_injective _ (gi _)]
  rfl

theorem Regular.mem_around (h : Regular n p) (i x : ℕ) (e : Edge) :
    e ∈ around p i x ↔ e ∈ edges p ∧ incident e (i+1,x) := by
  simp only [around, mem_union, mem_opt, fromLeft, fromRight, mem_image, mem_filter]
  constructor
  · rintro ((⟨a,rfl⟩|⟨a,rfl⟩) | (⟨z,⟨az,ax⟩,rfl⟩|⟨z,⟨az,ax⟩,rfl⟩))
    · have hx : x ≠ 0 := fun he => by subst x; rw [h.base] at a; contradiction
      refine ⟨by simpa [Nat.sub_add_cancel (show 1 ≤ x by omega)] using a, Or.inr ?_⟩
      simp [de, Nat.sub_add_cancel (show 1 ≤ x by omega)]
    · exact ⟨(de_mem _ _ _).mpr a, Or.inl rfl⟩
    · exact ⟨(ge_mem _ _ _).mpr az, Or.inr (by simp [ge,ax])⟩
    · exact ⟨(ge_mem _ _ _).mpr az, Or.inl (by simp [ge,ax])⟩
  · rintro ⟨(⟨j,y,hy,rfl⟩|⟨j,z,hz,rfl⟩),hi⟩
    · simp only [incident, de, Prod.mk.injEq, Nat.succ.injEq] at hi
      rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl (Or.inr ⟨hy,rfl⟩)
      · exact Or.inl (Or.inl ⟨hy,rfl⟩)
    · simp only [incident, ge, Prod.mk.injEq, Nat.succ.injEq] at hi
      rcases hi with ⟨rfl,hh⟩|⟨rfl,hh⟩
      · exact Or.inr (Or.inr ⟨z,⟨hz,hh⟩,rfl⟩)
      · exact Or.inr (Or.inl ⟨z,⟨hz,hh⟩,rfl⟩)

theorem covers_iff (h : Regular n p) : Perfect n p ↔ LineMatching n (edges p) := by
  constructor
  · intro hp
    refine ⟨h.legal, ?_⟩
    rintro ⟨i,x⟩ hi
    cases i with
    | zero => simp [inLines,width] at hi
    | succ i =>
      change x < width n (i+1) at hi
      have hc := h.around_card i x
      rw [(hp.2 i).2 x, if_pos hi] at hc
      simpa only [h.mem_around] using card_eq_one_iff_existsUnique.mp hc
  · intro hg
    refine ⟨h.valid, fun i => ⟨h.base i, ?_⟩⟩
    intro x
    rw [← h.around_card]
    split_ifs with hx
    · apply card_eq_one_iff_existsUnique.mpr
      simpa only [h.mem_around] using hg.2 (i+1,x) hx
    · apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨m, hv⟩ := (h.mem_around _ _ _).mp he
      have al := h.legal e m
      rcases hv with hl|hr
      · exact hx (hl ▸ al.1 : inLines n (i+1,x))
      · exact hx (hr ▸ al.2.1 : inLines n (i+1,x))
end DiagonalDimers.Square
