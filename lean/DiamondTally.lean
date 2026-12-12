/-
Count each plane from a square and two corner triangles, then compute
the growth of a slice in one pair of steps.
-/
import DiamondSlices
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
namespace DiamondNet
open Finset

def cornerMap (n : ℕ) (x : Σ _ : ℕ, ℕ) : Point :=
  ((n:ℤ) - x.1 + x.2, (n:ℤ) - x.2)

def corner (n : ℕ) : Finset Point :=
  ((range n).sigma fun i => range (i+1)).image (cornerMap n)

theorem corner_count (n : ℕ) : #(corner n) * 2 = (n+1)*n := by
  have hi : Function.Injective (cornerMap n) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    simp [cornerMap] at e
    have h : a = c := by omega
    have k : b = d := by omega
    rw [h,k]
  rw [corner,card_image_of_injective _ hi,card_sigma]
  simp only [card_range]
  have h := sum_range_id_mul_two (n+1)
  rw [sum_range_succ'] at h
  simpa using h

theorem mem_corner (z : Point) (n : ℕ) :
    z ∈ corner n ↔ z.1 ≤ n ∧ z.2 ≤ n ∧ (n:ℤ) < z.1 + z.2 := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp h
    simp only [mem_sigma,mem_range] at hi
    simp [cornerMap]
    omega
  · intro h
    apply mem_image.mpr
    refine ⟨⟨(2*(n:ℤ)-z.1-z.2).toNat,((n:ℤ)-z.2).toNat⟩,?_,?_⟩
    · simp only [mem_sigma,mem_range]
      omega
    · simp [cornerMap,Prod.ext_iff]
      omega

def flip (z : Point) : Point := (-z.1,-z.2)
def otherCorner (n : ℕ) := (corner n).image flip

theorem mem_otherCorner (z : Point) (n : ℕ) :
    z ∈ otherCorner n ↔ -(n:ℤ) ≤ z.1 ∧ -(n:ℤ) ≤ z.2 ∧ z.1 + z.2 < -(n:ℤ) := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    rw [mem_corner] at hx
    simp [flip]
    omega
  · intro h
    refine mem_image.mpr ⟨flip z,(mem_corner _ _).mpr ?_,by simp [flip]⟩
    simp [flip]
    omega

def box (b : Budget) : Finset Point :=
  let axis := Icc (-(b.2:ℤ)) (b.1:ℤ)
  axis ×ˢ axis

def hex (b : Budget) : Finset Point :=
  (box b).filter fun z => -(b.2:ℤ) ≤ z.1+z.2 ∧ z.1+z.2 ≤ b.1

theorem mem_hex (z : Point) (b : Budget) : z ∈ hex b ↔ InHex b z.1 z.2 := by
  simp [hex,box,InHex,and_assoc]

theorem decompose (b : Budget) :
    #(hex b) + #(corner b.1) + #(corner b.2) = (b.1 + b.2 + 1)^2 := by
  have neg : #(otherCorner b.2) = #(corner b.2) := by
    rw [otherCorner]
    apply card_image_of_injective
    intro u v he
    simpa [flip,Prod.ext_iff] using he
  have dis₁ : Disjoint (hex b) (corner b.1) := by
    rw [disjoint_left]
    intro v hv hc
    rw [mem_hex,InHex] at hv
    rw [mem_corner] at hc
    omega
  have dis₂ : Disjoint (hex b ∪ corner b.1) (otherCorner b.2) := by
    rw [disjoint_left]
    intro v hv hc
    rw [mem_union,mem_hex,InHex,mem_corner] at hv
    rw [mem_otherCorner] at hc
    omega
  have total : hex b ∪ corner b.1 ∪ otherCorner b.2 = box b := by
    ext v
    rw [mem_union,mem_union,mem_hex,InHex,mem_corner,mem_otherCorner]
    simp only [box, mem_product,mem_Icc]
    omega
  rw [← neg,← card_union_of_disjoint dis₁, ← card_union_of_disjoint dis₂,total]
  simp only [box,card_product,Int.card_Icc,sq]
  congr 1 <;> omega

def points (o : Point) (b : Budget) : Finset Point := (hex b).image (place o b)

theorem mem_points (o : Point) (b : Budget) (v : Point) :
    v ∈ points o b ↔ Disk o b v := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hi,rfl⟩ := mem_image.mp h
    exact ⟨i,j,(mem_hex _ _).mp hi,rfl⟩
  · rintro ⟨i,j,hi,rfl⟩
    exact mem_image.mpr ⟨(i,j),(mem_hex _ _).mpr hi,rfl⟩

theorem points_count (o : Point) (b : Budget) :
    2 * #(points o b) = (b.1+b.2+1)*(b.1+b.2+2) + 2*b.1*b.2 := by
  have inj : Function.Injective (place o b) := by
    intro u v h
    simp [place,Prod.ext_iff] at h
    exact Prod.ext (by omega) (by omega)
  rw [points,card_image_of_injective _ inj]
  have ht := decompose b
  have h₁ := corner_count b.1
  have h₂ := corner_count b.2
  have e : 2 * (#(hex b) + #(corner b.1) + #(corner b.2)) =
      (b.1+b.2+1)*(b.1+b.2+2) + 2*b.1*b.2 + ((b.1+1)*b.1+(b.2+1)*b.2) := by
    rw [ht]
    ring
  omega

def slice (o : Point) (s : ℕ → Bool) (m d : ℕ) : Finset Point :=
  points o (pad (span s d) (m-d))

def cross (s : ℕ → Bool) (d : ℕ) : ℕ := (span s d).1 * (span s d).2

theorem boundary (o : Point) (s : ℕ → Bool) (m : ℕ) :
    2 * #(slice o s m m) = (m+1)*(m+2) + 2*cross s m := by
  rw [slice,points_count]
  simp [pad,span_sum,cross,mul_assoc]

theorem gain (o : Point) (s : ℕ → Bool) {m d : ℕ} (h : d ≤ m) :
    #(slice o s (m+1) d) + 3*d = #(slice o s m d) + 6*(m+1) := by
  have e : m+1-d = m-d+1 := by omega
  have p := points_count o (pad (span s d) (m+1-d))
  have q := points_count o (pad (span s d) (m-d))
  let a := (span s d).1
  let b := (span s d).2
  have h₁ : a+b = d := span_sum s d
  have h₂ : m-d+d = m := Nat.sub_add_cancel h
  rw [e] at p
  simp only [pad] at p q
  unfold slice
  rw [e]
  have r :
      2 * #(points o (pad (span s d) (m-d+1))) =
      2 * #(points o (pad (span s d) (m-d))) + 6*(a+b) + 12*(m-d+1) := by
    simp only [pad]
    rw [p,q]
    unfold a b
    ring
  omega

end DiamondNet
