/-
Square board in diagonal coordinates. A cell (r,c) has line index
2n+c-r and position min(r,c). The square-coordinate equivalence is
proved separately. Index 0 and all indices at least 4n have width 0.
-/
import DimerPaths

set_option autoImplicit false
namespace DiagonalDimers
open Finset

def width (n i : ℕ) := min i (4*n-i)

/-- An ordinary grid edge, oriented from line i to line i+1. -/
def Link (n i x y : ℕ) : Prop :=
  x < width n i ∧ y < width n (i+1) ∧
    ((i < 2*n ∧ (y = x ∨ y = x+1)) ∨ (2*n ≤ i ∧ (x = y ∨ x = y+1)))

abbrev Grid := ℕ → Boundary
abbrev Diagonals := ℕ → ℕ → ℕ

/-- A placement records all grid edges and all diagonal edge indicators.
In diag i the physical line number is i+1. -/
@[ext] structure Placement where
  grid : Grid
  diag : Diagonals

def Valid (n : ℕ) (G : Grid) : Prop :=
  ∀ i, ∀ e ∈ G i, Link n i e.1 e.2

def Perfect (n : ℕ) (p : Placement) : Prop :=
  Valid n p.grid ∧ ∀ i, Line (width n (i+1)) (p.grid i) (p.grid (i+1)) (p.diag i)

def diagCount (n : ℕ) (p : Placement) :=
  ∑ i ∈ range (4*n), ∑ x ∈ range (width n (i+1)), p.diag i x

def gridCount (n : ℕ) (G : Grid) := ∑ i ∈ range (4*n), (G i).card

/-- The full set to count, with no shape restriction on a placement. -/
def Top (n : ℕ) := {p : Placement // Perfect n p ∧ diagCount n p = 2*n*(n-1)}

theorem Valid.empty {n : ℕ} {G : Grid} (h : Valid n G) (i : ℕ) (hi : i = 0 ∨ 4*n ≤ i) :
    G i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  have m := (h i e he).1
  unfold width at m
  omega

theorem Perfect.ext_grid {n : ℕ} {p q : Placement} (hp : Perfect n p) (hq : Perfect n q)
    (h : p.grid = q.grid) : p = q := by
  refine Placement.ext h ?_
  funext i
  have m := hp.2 i
  rw [h] at m
  exact Fits.unique m (hq.2 i)

theorem Perfect.line_count {n : ℕ} {p : Placement} (h : Perfect n p) (i : ℕ) :
    2 * (∑ x ∈ range (width n (i+1)), p.diag i x) +
      (p.grid i).card + (p.grid (i+1)).card = width n (i+1) :=
  line_total (h.2 i) (fun e he => (h.1 i e he).2.1)
    (fun e he => (h.1 (i+1) e he).1)

theorem sum_width (n : ℕ) : ∑ i ∈ range (4*n), width n (i+1) = 4*n*n := by
  rw [show 4*n = 2*n + 2*n by omega, sum_range_add]
  have h1 : ∑ i ∈ range (2*n), width n (i+1) = ∑ i ∈ range (2*n), (i+1) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold width
    omega
  have h2 : ∑ i ∈ range (2*n), width n (2*n+i+1) = ∑ i ∈ range (2*n), (2*n-1-i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    unfold width
    omega
  rw [h1, h2, ← sum_add_distrib]
  calc
    _ = ∑ _i ∈ range (2*n), 2*n := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      omega
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- Two endpoints per edge, one edge at each cell. -/
theorem Perfect.edge_count {n : ℕ} {p : Placement} (h : Perfect n p) :
    diagCount n p + gridCount n p.grid = 2*n*n := by
  have s := Finset.sum_congr (s₁ := range (4*n)) rfl (fun i _ => h.line_count i)
  rw [sum_width, sum_add_distrib, sum_add_distrib, ← Finset.mul_sum] at s
  have e : (p.grid 0).card = (p.grid (4*n)).card := by
    rw [h.1.empty _ (.inl rfl), h.1.empty _ (.inr le_rfl)]
  have t := shift_sum (fun i => (p.grid i).card) (4*n) e
  rw [t] at s
  unfold diagCount gridCount
  rw [show 4*n*n = 2*(2*n*n) by ring] at s
  omega

theorem sum_by_two (f : ℕ → ℕ) (k : ℕ) :
    ∑ i ∈ range (2*k), f i = ∑ j ∈ range k, (f (2*j) + f (2*j+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, add_assoc]

theorem width_odd {n j : ℕ} (hj : j < 2*n) : width n (2*j+1) % 2 = 1 := by
  unfold width
  omega

theorem width_even (n j : ℕ) : width n (2*j) % 2 = 0 := by
  unfold width
  omega

theorem grid_odd_sum (n : ℕ) (G : Grid) :
    gridCount n G = ∑ j ∈ range (2*n), ((G (2*j)).card + (G (2*j+1)).card) := by
  rw [gridCount, show 4*n = 2*(2*n) by omega, sum_by_two]

theorem Perfect.odd_min {n : ℕ} {p : Placement} (h : Perfect n p) (j : ℕ) (hj : j < 2*n) :
    1 ≤ (p.grid (2*j)).card + (p.grid (2*j+1)).card := by
  have := h.line_count (2*j)
  have := width_odd hj
  omega

theorem Perfect.minimum {n : ℕ} {p : Placement} (h : Perfect n p) :
    2*n ≤ gridCount n p.grid := by
  rw [grid_odd_sum]
  simpa using sum_le_sum (s := range (2*n)) fun j hj => h.odd_min j (mem_range.mp hj)

theorem edge_arith (n : ℕ) : 2*n*(n-1) + 2*n = 2*n*n := by
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.succ_sub_one]; ring

theorem Perfect.maximum {n : ℕ} {p : Placement} (h : Perfect n p) :
    diagCount n p ≤ 2*n*(n-1) := by
  have := h.edge_count
  have := h.minimum
  have := edge_arith n
  omega

theorem Top.odd_one {n : ℕ} (p : Top n) (j : ℕ) (hj : j < 2*n) :
    (p.val.grid (2*j)).card + (p.val.grid (2*j+1)).card = 1 := by
  have eq : gridCount n p.val.grid = 2*n := by
    have h := p.property.1.edge_count
    rw [p.property.2, ← edge_arith] at h
    omega
  rw [grid_odd_sum] at eq
  have m := (sum_eq_sum_iff_of_le (s := range (2*n)) (fun i hi =>
    p.property.1.odd_min i (mem_range.mp hi))).mp (by simpa using eq.symm)
  exact (m j (mem_range.mpr hj)).symm

/-- In a maximizing tiling the boundary counts repeat 0,1,1,0. -/
theorem Top.block {n : ℕ} (p : Top n) (s : ℕ) (hs : s < n) :
    p.val.grid (4*s) = ∅ ∧ (p.val.grid (4*s+1)).card = 1 ∧
    (p.val.grid (4*s+2)).card = 1 ∧ p.val.grid (4*s+3) = ∅ := by
  have first : ∀ t : ℕ, t < n → p.val.grid (4*t) = ∅ → (p.val.grid (4*t+1)).card = 1 ∧
      (p.val.grid (4*t+2)).card = 1 ∧ p.val.grid (4*t+3) = ∅ := by
    intro t ht hg
    have a := p.odd_one (2*t) (by omega)
    have b := p.odd_one (2*t+1) (by omega)
    rw [show 2*(2*t) = 4*t by omega, hg, card_empty] at a
    rw [show 2*(2*t+1) = 4*t+2 by omega] at b
    have c := p.property.1.line_count (4*t+1)
    rw [show 4*t+1+1 = 4*t+2 by omega] at c
    rw [show 4*t+2+1 = 4*t+3 by omega] at b
    have w := width_even n (2*t+1)
    rw [show 2*(2*t+1) = 4*t+2 by omega] at w
    rw [← card_eq_zero]
    omega
  have empty : p.val.grid (4*s) = ∅ := by
    induction s with
    | zero => exact p.property.1.1.empty 0 (.inl rfl)
    | succ t ih =>
      have hb := (first t (by omega) (ih (by omega))).2.2
      have a := p.odd_one (2*(t+1)) (by omega)
      rw [show 2*(2*(t+1)) = 4*(t+1) by omega] at a
      have c := p.property.1.line_count (4*t+3)
      rw [hb, card_empty, show 4*t+3+1 = 4*(t+1) by omega] at c
      have w := width_even n (2*(t+1))
      rw [show 2*(2*(t+1)) = 4*(t+1) by omega] at w
      rw [← card_eq_zero]
      omega
  exact ⟨empty, first s hs empty⟩

end DiagonalDimers
