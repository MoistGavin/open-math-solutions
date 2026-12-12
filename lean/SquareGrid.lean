/-
Dawid Ryłko's A403080 conjecture on the original 2n by 2n square.
Source https://oeis.org/A403080, December 2026.
The final theorem uses sets of edges, not a recurrence for the answer.
-/
import DiagonalMatchings
import DimerIncidence

set_option autoImplicit false
noncomputable section
namespace DiagonalDimers.Square
open Finset

variable {n : ℕ} {p : Placement} {S : Set Edge}

/- Read the grid and diagonal edges of a matching as individual entries. -/
open Classical in
def records (n : ℕ) (S : Set Edge) : Placement where
  grid i := ((range (width n i)) ×ˢ (range (width n (i+1)))).filter fun a => ge i a ∈ S
  diag i x := if 0 < x ∧ de i (x-1) ∈ S then 1 else 0

theorem grid_record (h : LineMatching n S) (i : ℕ) (a : ℕ × ℕ) :
    a ∈ (records n S).grid i ↔ ge i a ∈ S := by
  simp only [records, mem_filter, mem_product, mem_range]
  exact ⟨fun b => b.2, fun b => ⟨⟨(h.1 _ b).1, (h.1 _ b).2.1⟩,b⟩⟩

theorem diag_record (n : ℕ) (S : Set Edge) (i x : ℕ) :
    (records n S).diag i (x+1) = 1 ↔ de i x ∈ S := by
  simp [records]

theorem records_ok (h : LineMatching n S) : Regular n (records n S) := by
  constructor
  · intro i a ha
    have m := h.1 _ ((grid_record h i a).mp ha)
    simpa [along, sameLine, ge, inLines] using m.2.2
  · intro i
    simp [records]
  · intro i x
    simp only [records]
    split_ifs <;> omega
  · intro i x hx
    exact (h.1 _ ((diag_record _ _ _ _).mp hx)).2.1

theorem edges_records (h : LineMatching n S) : edges (records n S) = S := by
  apply Set.ext
  intro e
  constructor
  · rintro (⟨i,x,hx,rfl⟩|⟨i,a,ha,rfl⟩)
    · exact (diag_record _ _ _ _).mp hx
    · exact (grid_record h i _).mp ha
  · intro he
    have m := h.1 e he
    rcases e with ⟨⟨i,x⟩,⟨j,y⟩⟩
    simp only [along, sameLine, inLines] at m
    rcases m.2.2 with ⟨rfl,rfl⟩|⟨rfl,_⟩
    · cases i with
      | zero => simp [width] at m
      | succ i => exact (de_mem _ i x).mpr ((diag_record _ _ i x).mpr he)
    · exact (ge_mem _ i (x,y)).mpr ((grid_record h i _).mpr he)

theorem records_perfect (h : LineMatching n S) : Perfect n (records n S) :=
  (covers_iff (records_ok h)).mpr (by rw [edges_records h]; exact h)

/-- A finite set of names for the diagonal edges in the placement. -/
def selected (n : ℕ) (p : Placement) : Finset (Σ _i : ℕ, ℕ) :=
  (range (4*n)).sigma fun i => (range (width n (i+1))).filter fun x => p.diag i (x+1) = 1

theorem selected_size (h : Perfect n p) : (selected n p).card = diagCount n p := by
  rw [selected, card_sigma, diagCount]
  apply sum_congr rfl
  intro i _
  let w := width n (i+1)
  have hd : p.diag i 0 = p.diag i w :=
    (h.2 i).1.trans (Fits.stop (h.2 i) le_rfl).symm
  rw [card_filter, ← shift_sum _ _ hd]
  apply sum_congr rfl
  intro x _
  have := (regular_of_perfect h).binary i (x+1)
  split_ifs <;> omega

theorem count_eq (h : Perfect n p) : count sameLine (edges p) = diagCount n p := by
  have reg := regular_of_perfect h
  let f : ↥(selected n p) → {e : Edge // e ∈ edges p ∧ sameLine e} := fun a =>
    ⟨de a.val.1 a.val.2, (de_mem _ _ _).mpr
      (mem_filter.mp (mem_sigma.mp a.property).2).2, rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨i,x⟩,mi⟩ ⟨⟨j,y⟩,mj⟩ he
      have a : de i x = de j y := congrArg Subtype.val he
      obtain ⟨rfl,rfl⟩ := de_eq.mp a
      rfl
    · rintro ⟨_,(⟨i,x,hx,rfl⟩|⟨i,a,ha,rfl⟩),hs⟩
      · have hb := reg.inside i x hx
        unfold width at hb
        have hm : (⟨i,x⟩ : Σ _i : ℕ, ℕ) ∈ selected n p := by
          rw [selected, mem_sigma, mem_filter, mem_range, mem_range]
          exact ⟨show i < 4*n by omega, show x < width n (i+1) by unfold width; omega, hx⟩
        exact ⟨⟨_,hm⟩,rfl⟩
      · simp [sameLine,ge] at hs
  rw [count, ← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card,
    Fintype.card_coe, selected_size h]

def toMatching (p : Top n) : MaxLines n :=
  ⟨edges p.val, (covers_iff (regular_of_perfect p.property.1)).mp p.property.1,
    (count_eq p.property.1).trans p.property.2⟩

def toRecord (S : MaxLines n) : Top n := by
  have h := S.property.1
  refine ⟨records n S.val, records_perfect h, ?_⟩
  rw [← count_eq (records_perfect h), edges_records h, S.property.2]

def recordEquiv (n : ℕ) : Top n ≃ MaxLines n where
  toFun := toMatching
  invFun := toRecord
  left_inv p := Subtype.ext (records_unique (records_ok (toMatching p).property.1)
    (regular_of_perfect p.property.1) (edges_records (toMatching p).property.1))
  right_inv S := Subtype.ext (edges_records S.property.1)

/-- Full bijection from local choices to perfect matchings in square coordinates. -/
def squareEquiv (n : ℕ) : Choices n ≃ MaxSquare n :=
  (blockEquiv n).trans ((recordEquiv n).trans (translate n).symm)

/-- Every perfect matching has at most 2n(n-1) diagonal edges. -/
theorem upper (h : Matching n S) : count diagonal S ≤ 2*n*(n-1) := by
  have hl := into_lines h
  have hb := (records_perfect hl).maximum
  rw [← count_eq (records_perfect hl), edges_records hl, ← change_count h] at hb
  exact hb

/-- The last entry in every row of OEIS A403080, including the empty grid.
The vertices are ordinary row-column pairs. Horizontal edges point right,
vertical edges up and diagonal edges down-right to specify each edge once. -/
theorem a403080_square (n : ℕ) :
    Nat.card {S : Set ((ℕ × ℕ) × (ℕ × ℕ)) //
      Matching n S ∧ Nat.card {e : Edge // e ∈ S ∧
        e.2.1 = e.1.1+1 ∧ e.2.2 = e.1.2+1} = 2*n*(n-1)} =
      if n%2 = 0 then (n.factorial)^2
      else (n-1).factorial * (n+1).factorial := by
  change Nat.card (MaxSquare n) = _
  rw [Nat.card_congr (translate n), ← Nat.card_congr (recordEquiv n)]
  exact a403080 n

theorem attained (n : ℕ) : ∃ S : Set Edge, Matching n S ∧ count diagonal S = 2*n*(n-1) := by
  have h : 0 < Nat.card (MaxSquare n) := by
    rw [Nat.card_congr (translate n), ← Nat.card_congr (recordEquiv n), extremes]
    exact Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  obtain ⟨p⟩ := (Nat.card_pos_iff.mp h).1
  exact ⟨p.val,p.property⟩
end DiagonalDimers.Square
