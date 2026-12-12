/-
Disjoint layer counts for the vertices reached after an exact number
of steps, and their conversion to counts at exact distance.
-/
import DiamondWalks
import DiamondTally

set_option autoImplicit false
namespace DiamondNet
open Finset

def plane (g : Stack) (t : Bool) (k : ℤ) (P : Finset Point) : Finset Atom :=
  P.image (fun v => site g k v t)

theorem mem_plane (g : Stack) (t u : Bool) (k j : ℤ) (P : Finset Point) (v : Point) :
    site g j v u ∈ plane g t k P ↔ (k = j ∧ t = u ∧ v ∈ P) := by
  simp [plane,site, and_assoc,and_left_comm,and_comm]

theorem plane_count (g : Stack) (t : Bool) (k : ℤ) (P : Finset Point) :
    #(plane g t k P) = #P := by
  apply card_image_of_injective
  intro x y h
  exact congrArg Atom.p h

theorem plane_key {g : Stack} {t : Bool} {k : ℤ} {P : Finset Point} {v : Atom}
    (h : v ∈ plane g t k P) : v.k = g.base + k := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp h
  rfl

def north (g : Stack) (t : Bool) (m i : ℕ) : Finset Atom :=
  plane g t i (slice g.origin g.up m i)

def south (g : Stack) (t : Bool) (l i : ℕ) : Finset Atom :=
  plane g t (-((i:ℤ)+1)) (slice g.origin g.dn l (i+1))

def region (g : Stack) (t : Bool) (m l : ℕ) : Finset Atom :=
  ((range (m+1)).biUnion (north g t m)) ∪ ((range l).biUnion (south g t l))

def northCount (g : Stack) (m : ℕ) : ℕ :=
  ∑ i ∈ range (m+1), #(slice g.origin g.up m i)

def southCount (g : Stack) (l : ℕ) : ℕ :=
  ∑ i ∈ range l, #(slice g.origin g.dn l (i+1))

theorem region_count (g : Stack) (t : Bool) (m l : ℕ) :
    #(region g t m l) = northCount g m + southCount g l := by
  have hu : (↑(range (m+1)) : Set ℕ).PairwiseDisjoint (north g t m) := by
    intro i _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro v hi hj
    have a := plane_key hi
    have b := plane_key hj
    omega
  have hd : (↑(range l) : Set ℕ).PairwiseDisjoint (south g t l) := by
    intro i _ j _ ne
    rw [Function.onFun,disjoint_left]
    intro v hi hj
    have a := plane_key hi
    have b := plane_key hj
    omega
  have dis : Disjoint ((range (m+1)).biUnion (north g t m))
      ((range l).biUnion (south g t l)) := by
    rw [disjoint_left]
    intro v hi hj
    obtain ⟨i,_,ha⟩ := mem_biUnion.mp hi
    obtain ⟨j,_,hb⟩ := mem_biUnion.mp hj
    have a := plane_key ha
    have b := plane_key hb
    omega
  rw [region,card_union_of_disjoint dis,card_biUnion hu,card_biUnion hd]
  simp only [north,south,plane_count,northCount,southCount]

theorem region_positive (g : Stack) (t u : Bool) (m l i : ℕ) (v : Point) :
    site g i v u ∈ region g t m l ↔ t = u ∧ Band g.origin g.up m i v := by
  simp only [region,mem_union,mem_biUnion,north,south,mem_plane,mem_range]
  constructor
  · rintro (⟨j,hj,he,h,hv⟩|⟨j,_,he,_,_⟩)
    · obtain rfl : j = i := by omega
      exact ⟨h,by omega,(mem_points _ _ _).mp hv⟩
    · omega
  · rintro ⟨h,hi,hv⟩
    exact Or.inl ⟨i,by omega,rfl,h,(mem_points _ _ _).mpr hv⟩

theorem region_negative (g : Stack) (t u : Bool) (m l i : ℕ) (v : Point) :
    site g (-((i:ℤ)+1)) v u ∈ region g t m l ↔ t = u ∧ Band g.origin g.dn l (i+1) v := by
  simp only [region,mem_union,mem_biUnion,north,south,mem_plane,mem_range]
  constructor
  · rintro (⟨j,_,he,_,_⟩|⟨j,hj,he,h,hv⟩)
    · omega
    · obtain rfl : j = i := by omega
      exact ⟨h,by omega,(mem_points _ _ _).mp hv⟩
  · rintro ⟨h,hi,hv⟩
    exact Or.inr ⟨i,by omega,rfl,h,(mem_points _ _ _).mpr hv⟩

theorem site_cases (g : Stack) (v : Atom) :
    ∃ k p t, v = site g k p t := by
  rcases v with ⟨k,p,t⟩
  exact ⟨k-g.base,p,t,by simp [site]⟩

theorem even_region (g : Stack) (m : ℕ) :
    {v | Reach g (2*m) v} = ↑(region g false m m) := by
  ext v
  obtain ⟨k,p,t,rfl⟩ := site_cases g v
  change Reach g (2*m) (site g k p t) ↔ site g k p t ∈ region g false m m
  have ht (h : Reach g (2*m) (site g k p t)) : t = false := by
    have hc := colour g h
    simp [site] at hc
    exact hc
  cases k with
  | ofNat i =>
    rw [show Int.ofNat i = (i:ℤ) by rfl,region_positive]
    cases t with
    | false => simp only [even_reach,low_positive,true_and]
    | true => exact iff_of_false (fun h => Bool.noConfusion (ht h)) (by simp)
  | negSucc i =>
    rw [show Int.negSucc i = -((i:ℤ)+1) by omega,region_negative]
    cases t with
    | false =>
      rw [even_reach, show -((i:ℤ)+1) = -↑(i+1) by omega, low_negative]
      simp
    | true => exact iff_of_false (fun h => Bool.noConfusion (ht h)) (by simp)

theorem odd_region (g : Stack) (m : ℕ) :
    {v | Reach g (2*m+1) v} = ↑(region g true m (m+1)) := by
  ext v
  obtain ⟨k,p,t,rfl⟩ := site_cases g v
  change Reach g (2*m+1) (site g k p t) ↔ site g k p t ∈ region g true m (m+1)
  have ht (h : Reach g (2*m+1) (site g k p t)) : t = true :=
    (colour g h).mpr (by omega)
  cases k with
  | ofNat i =>
    rw [show Int.ofNat i = (i:ℤ) by rfl,region_positive]
    cases t with
    | true => simp only [odd_reach,high_positive,true_and]
    | false => exact iff_of_false (fun h => Bool.noConfusion (ht h)) (by simp)
  | negSucc i =>
    rw [show Int.negSucc i = -((i:ℤ)+1) by omega,region_negative]
    cases t with
    | true => simp only [odd_reach,high_negative,true_and]
    | false => exact iff_of_false (fun h => Bool.noConfusion (ht h)) (by simp)

theorem reach_finite (g : Stack) (n : ℕ) : {v | Reach g n v}.Finite := by
  rcases show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega with h|h
  · rw [h,even_region]
    exact Finset.finite_toSet _
  · rw [h,odd_region]
    exact Finset.finite_toSet _

theorem sphere_finite (g : Stack) (n : ℕ) : (sphere g n).Finite :=
  (reach_finite g n).subset fun _ h => h.1

noncomputable def volume (g : Stack) (n : ℕ) := {v | Reach g n v}.ncard

theorem volume_even (g : Stack) (m : ℕ) :
    volume g (2*m) = northCount g m + southCount g m := by
  rw [volume,even_region,Set.ncard_coe_finset,region_count]

theorem volume_odd (g : Stack) (m : ℕ) :
    volume g (2*m+1) = northCount g m + southCount g (m+1) := by
  rw [volume,odd_region,Set.ncard_coe_finset,region_count]

theorem shell_volume (g : Stack) (n : ℕ) :
    coord g (n+2) + volume g n = volume g (n+2) := by
  have h : {v | Reach g n v} ⊆ {v | Reach g (n+2) v} := fun _ hv => two_more g hv
  rw [coord,volume,volume,sphere_eq,Set.ncard_sdiff h (reach_finite g n)]
  exact Nat.sub_add_cancel (Set.ncard_le_ncard h (reach_finite g _))

end DiamondNet
