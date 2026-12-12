/-
The bijection that counts the last entry of each row of A403080.
In a block, a and b are the slots on the middle line reached from
the preceding and following line, respectively.
-/
import DimerBoard

set_option autoImplicit false
namespace DiagonalDimers
open Finset

def PairOfSlots (w : ℕ) :=
  {z : ℕ × ℕ // z.1 < w ∧ z.2 < w ∧ Partners z.1 z.2}

abbrev Choices (n : ℕ) := (s : Fin n) → PairOfSlots (width n (4*s.val+2))

/-- From a middle slot there is exactly one adjacent even slot
on each of the two outside lines. -/
def prevSlot (n s a : ℕ) :=
  if 4*s+1 < 2*n then a - a%2 else a + a%2

def nextSlot (n s b : ℕ) :=
  if 4*s+2 < 2*n then b + b%2 else b - b%2

theorem prev_spec {n s a : ℕ} (ha : a < width n (4*s+2)) :
    Link n (4*s+1) (prevSlot n s a) a ∧ prevSlot n s a % 2 = 0 := by
  unfold Link prevSlot width at *
  split_ifs <;> omega

theorem next_spec {n s b : ℕ} (hb : b < width n (4*s+2)) :
    Link n (4*s+2) b (nextSlot n s b) ∧ nextSlot n s b % 2 = 0 := by
  unfold Link nextSlot width at *
  split_ifs <;> omega

theorem prev_unique {n s a x : ℕ} (hx : Link n (4*s+1) x a) (he : x%2 = 0) :
    x = prevSlot n s a := by
  unfold Link at hx
  unfold prevSlot
  split_ifs <;> omega

theorem next_unique {n s b y : ℕ} (hy : Link n (4*s+2) b y) (he : y%2 = 0) :
    y = nextSlot n s b := by
  unfold Link at hy
  unfold nextSlot
  split_ifs <;> omega

/-- All boundary sets determined by the middle slots. -/
def assemble {n : ℕ} (f : Choices n) (i : ℕ) : Boundary :=
  if h : i/4 < n then
    let z := (f ⟨i/4,h⟩).val
    if i%4 = 1 then {(prevSlot n (i/4) z.1, z.1)}
    else if i%4 = 2 then {(z.2, nextSlot n (i/4) z.2)}
    else ∅
  else ∅

variable {n : ℕ}

@[simp] theorem asm_zero (f : Choices n) (s : ℕ) : assemble f (4*s) = ∅ := by
  unfold assemble
  split_ifs <;> first | rfl | omega

@[simp] theorem asm_three (f : Choices n) (s : ℕ) : assemble f (4*s+3) = ∅ := by
  unfold assemble
  split_ifs <;> first | rfl | omega

@[simp] theorem asm_one (f : Choices n) (s : ℕ) (hs : s < n) :
    assemble f (4*s+1) =
      {(prevSlot n s (f ⟨s,hs⟩).val.1, (f ⟨s,hs⟩).val.1)} := by
  simp [assemble, show (4*s+1)/4 = s by omega, show (4*s+1)%4 = 1 by omega, hs]
  rw [congrArg (fun j : Fin n => (f j).val)
    (show (⟨(4*s+1)/4, by omega⟩ : Fin n) = ⟨s,hs⟩ from Fin.ext (by dsimp; omega))]
  exact ⟨rfl, rfl⟩

@[simp] theorem asm_two (f : Choices n) (s : ℕ) (hs : s < n) :
    assemble f (4*s+2) =
      {((f ⟨s,hs⟩).val.2, nextSlot n s (f ⟨s,hs⟩).val.2)} := by
  simp [assemble, show (4*s+2)/4 = s by omega, show (4*s+2)%4 = 2 by omega, hs]
  rw [congrArg (fun j : Fin n => (f j).val)
    (show (⟨(4*s+2)/4, by omega⟩ : Fin n) = ⟨s,hs⟩ from Fin.ext (by dsimp; omega))]
  exact ⟨rfl, rfl⟩

theorem asm_end (f : Choices n) (i : ℕ) (hi : 4*n ≤ i) :
    assemble f i = ∅ := by
  simp [assemble, show ¬i/4 < n by omega]

theorem assemble_inj : Function.Injective (assemble (n := n)) := by
  intro f g h
  funext s
  apply Subtype.ext
  apply Prod.ext
  · have m := congrFun h (4*s.val+1)
    rw [asm_one _ _ s.isLt, asm_one _ _ s.isLt, singleton_inj, Prod.mk.injEq] at m
    exact m.2
  · have m := congrFun h (4*s.val+2)
    rw [asm_two _ _ s.isLt, asm_two _ _ s.isLt, singleton_inj, Prod.mk.injEq] at m
    exact m.1

theorem four_cases (i : ℕ) :
    i = 4*(i/4) ∨ i = 4*(i/4)+1 ∨ i = 4*(i/4)+2 ∨ i = 4*(i/4)+3 := by omega

theorem assemble_valid (f : Choices n) : Valid n (assemble f) := by
  intro i e he
  by_cases hi : 4*n ≤ i
  · simp [asm_end f i hi] at he
  generalize hs : i/4 = s
  have hsn : s < n := by omega
  have h := four_cases i
  rw [hs] at h
  rcases h with rfl|rfl|rfl|rfl
  · simp at he
  · rw [asm_one f s hsn, mem_singleton] at he
    subst e
    exact (prev_spec (n := n) (s := s) (f ⟨s,hsn⟩).property.1).1
  · rw [asm_two f s hsn, mem_singleton] at he
    subst e
    exact (next_spec (n := n) (s := s) (f ⟨s,hsn⟩).property.2.1).1
  · simp at he

theorem assemble_lines (f : Choices n) (i : ℕ) :
    ∃ d, Line (width n (i+1)) (assemble f i) (assemble f (i+1)) d := by
  unfold Line
  by_cases hi : 4*n ≤ i
  · rw [asm_end _ i hi, asm_end _ (i+1) (by omega), no_holes]
    apply fill_zero
    unfold width
    omega
  set s := i/4
  have hs : s < n := by omega
  have a := (f ⟨s,hs⟩).property
  have hl := prev_spec (n := n) (s := s) a.1
  have hr := next_spec (n := n) (s := s) a.2.1
  rcases four_cases i with h|h|h|h
  · rw [show i = 4*s from h, asm_zero, asm_one f s hs, right_hole]
    exact fill_one (by unfold width; omega) hl.1.1 hl.2
  · rw [show i = 4*s+1 from h, show 4*s+1+1 = 4*s+2 by omega,
      asm_one f s hs, asm_two f s hs, pair_holes]
    exact fill_two (by unfold width; omega) a.1 a.2.1 a.2.2
  · rw [show i = 4*s+2 from h, show 4*s+2+1 = 4*s+3 by omega,
      asm_two f s hs, asm_three, left_hole]
    exact fill_one (by unfold width; omega) hr.1.2.1 hr.2
  · rw [show i = 4*s+3 from h, show 4*s+3+1 = 4*(s+1) by omega,
      asm_three, asm_zero, no_holes]
    exact fill_zero (by unfold width; omega)

theorem assemble_count (f : Choices n) : gridCount n (assemble f) = 2*n := by
  rw [grid_odd_sum]
  calc
    _ = ∑ _i ∈ range (2*n), (1:ℕ) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      set s := i/2
      have hs : s < n := by omega
      have a : 2*i = 4*s ∨ 2*i = 4*s+2 := by omega
      rcases a with h|h
      · rw [h, asm_zero, asm_one f s hs, card_empty, card_singleton]
      · rw [h, show 4*s+2+1 = 4*s+3 by omega, asm_two f s hs, asm_three,
          card_singleton, card_empty]
    _ = _ := by simp

theorem assembled (f : Choices n) : ∃ p : Top n, p.val.grid = assemble f := by
  choose d hd using assemble_lines f
  let q : Placement := ⟨assemble f, d⟩
  have hq : Perfect n q := ⟨assemble_valid f, hd⟩
  have ht : diagCount n q = 2*n*(n-1) := by
    have h := hq.edge_count
    change diagCount n q + gridCount n (assemble f) = _ at h
    rw [assemble_count, ← edge_arith] at h
    omega
  exact ⟨⟨q,hq,ht⟩,rfl⟩


/-- Recover the two middle slots from an arbitrary maximizing placement.
Both outside endpoints are forced by parity, including at the widest line. -/
theorem recover (p : Top n) (s : Fin n) :
    ∃ z : PairOfSlots (width n (4*s.val+2)),
      p.val.grid (4*s.val+1) = {(prevSlot n s.val z.val.1, z.val.1)} ∧
      p.val.grid (4*s.val+2) = {(z.val.2, nextSlot n s.val z.val.2)} := by
  obtain ⟨h0,h1,h2,h3⟩ := p.block s.val s.isLt
  obtain ⟨⟨x,u⟩,hl⟩ := card_eq_one.mp h1
  obtain ⟨⟨v,y⟩,hr⟩ := card_eq_one.mp h2
  have al : Link n (4*s.val+1) x u := p.property.1.1 _ (x,u) (by rw [hl]; simp)
  have ar : Link n (4*s.val+2) v y := p.property.1.1 _ (v,y) (by rw [hr]; simp)
  have l := p.property.1.2 (4*s.val)
  have m := p.property.1.2 (4*s.val+1)
  have r := p.property.1.2 (4*s.val+2)
  rw [Line, h0, hl, right_hole] at l
  rw [Line, show 4*s.val+1+1 = 4*s.val+2 by omega, hl, hr, pair_holes] at m
  rw [Line, show 4*s.val+2+1 = 4*s.val+3 by omega, hr, h3, left_hole] at r
  have ex := prev_unique al (single_even l al.1)
  have ey := next_unique ar (single_even r ar.2.1)
  have ok := holes_paired m al.2.1 ar.1
  refine ⟨⟨(u,v),al.2.1,ar.1,ok⟩, ?_, ?_⟩
  · change p.val.grid _ = {(prevSlot n s.val u, u)}
    rw [hl, ex]
  · change p.val.grid _ = {(v, nextSlot n s.val v)}
    rw [hr, ey]

theorem disassemble (p : Top n) : ∃ f : Choices n, p.val.grid = assemble f := by
  choose f hf using recover p
  refine ⟨f, ?_⟩
  funext i
  by_cases hi : 4*n ≤ i
  · rw [asm_end f i hi, p.property.1.1.empty i (.inr hi)]
  set s := i/4
  have hs : s < n := by omega
  have b := p.block s hs
  rcases four_cases i with h|h|h|h
  · rw [show i = 4*s from h, asm_zero]
    exact b.1
  · rw [show i = 4*s+1 from h, asm_one _ _ hs]
    exact (hf ⟨s,hs⟩).1
  · rw [show i = 4*s+2 from h, asm_two _ _ hs]
    exact (hf ⟨s,hs⟩).2
  · rw [show i = 4*s+3 from h, asm_three]
    exact b.2.2.2

noncomputable def buildTop (f : Choices n) : Top n := (assembled f).choose

theorem buildTop_grid (f : Choices n) : (buildTop f).val.grid = assemble f :=
  (assembled f).choose_spec

noncomputable def blockEquiv (n : ℕ) : Choices n ≃ Top n := by
  apply Equiv.ofBijective buildTop
  constructor
  · intro f g h
    apply assemble_inj
    rw [← buildTop_grid, ← buildTop_grid, h]
  · intro p
    obtain ⟨f,hf⟩ := disassemble p
    exact ⟨f, Subtype.ext (Perfect.ext_grid (buildTop f).property.1 p.property.1
      ((buildTop_grid f).trans hf.symm))⟩

end DiagonalDimers
