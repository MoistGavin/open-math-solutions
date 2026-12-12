/-
The alternating path with both endpoint primes, used for special
prime indices by Price and GPT-5.5 Pro in the discussion of Erdős
problem 983. Here it works for every feasible t of either parity.
A missing vertex gives an injection of the covered numbers into S.
-/
import PrimeSupport

set_option autoImplicit false
namespace PrimeSupport
open Finset

/-- Permute the first t indices in the order t-1, 0, t-2, 1, ... -/
def zig (t j : ℕ) : ℕ :=
  if j < t then (if j%2 = 0 then t-1-j/2 else j/2) else j

theorem zig_inj (t : ℕ) : Function.Injective (zig t) := by
  intro i j h
  unfold zig at h
  split_ifs at h <;> omega

theorem zig_lt {t j k : ℕ} (ht : t ≤ k) (hj : j < k) : zig t j < k := by
  unfold zig
  split_ifs <;> omega

theorem zig_sum {t i : ℕ} (hi : 0 < i) (hit : i < t) :
    zig t (i-1) + zig t i < t := by
  unfold zig
  split_ifs <;> omega

noncomputable def vertex (t j : ℕ) : ℕ := P (zig t j)

theorem vertex_prime (t j : ℕ) : Nat.Prime (vertex t j) := primeP _

theorem vertex_inj (t : ℕ) : Function.Injective (vertex t) :=
  monoP.injective.comp (zig_inj t)

theorem vertex_le {n t j : ℕ} (ht : t ≤ n.primeCounting) (hj : j < n.primeCounting) :
    vertex t j ≤ n := (P_le_iff _ n).mpr (zig_lt ht hj)

theorem Fits.adjacent {n t i : ℕ} (h : Fits n t) (hi : 0 < i) (hit : i < t) :
    vertex t (i-1) * vertex t i ≤ n := by
  have hsum := zig_sum hi hit
  rcases lt_trichotomy (zig t (i-1)) (zig t i) with hlt | he | hgt
  · exact h.product hlt hsum
  · have := zig_inj t he
    omega
  · rw [Nat.mul_comm]
    exact h.product hgt (by omega)

/-- At indices 0 through t the two endpoint primes enclose the t-1
edge products. The remaining indices list the unused primes. -/
noncomputable def entry (t i : ℕ) : ℕ :=
  if i = 0 then vertex t 0
  else if i < t then vertex t (i-1) * vertex t i
  else vertex t (i-1)

theorem entry_pos (t i : ℕ) : 0 < entry t i := by
  unfold entry
  split_ifs
  · exact (vertex_prime _ _).pos
  · exact Nat.mul_pos (vertex_prime _ _).pos (vertex_prime _ _).pos
  · exact (vertex_prime _ _).pos

theorem Fits.entry_le {n t i : ℕ} (h : Fits n t) (ht : 2 ≤ t)
    (hi : i ≤ n.primeCounting) : entry t i ≤ n := by
  have hcnt := h.prime_count ht
  unfold entry
  split_ifs with h0 hit
  · exact vertex_le hcnt (by omega)
  · exact h.adjacent (by omega) hit
  · exact vertex_le hcnt (by omega)

theorem vertex_dvd_entry {t : ℕ} (ht : 2 ≤ t) (i j : ℕ) :
    vertex t j ∣ entry t i ↔ (i < t ∧ j = i) ∨ (0 < i ∧ j+1 = i) := by
  unfold entry
  split_ifs <;> simp only [(vertex_prime t j).dvd_mul,
    Nat.prime_dvd_prime_iff_eq (vertex_prime _ _) (vertex_prime _ _),
    (vertex_inj t).eq_iff] <;> omega

theorem entry_ne {t i k : ℕ} (ht : 2 ≤ t) (hik : i < k) : entry t i ≠ entry t k := by
  intro he
  have equiv (j : ℕ) :=
    (vertex_dvd_entry ht i j).symm.trans
      ((show vertex t j ∣ entry t i ↔ vertex t j ∣ entry t k by rw [he]).trans
        (vertex_dvd_entry ht k j))
  have h1 := equiv (i-1)
  have h2 := equiv 1
  omega

theorem entry_inj {t : ℕ} (ht : 2 ≤ t) : Function.Injective (entry t) := by
  intro i k he
  exact le_antisymm (le_of_not_gt fun h => entry_ne ht h he.symm)
    (le_of_not_gt fun h => entry_ne ht h he)

theorem missing_vertex {t : ℕ} {S : Finset ℕ} (hsmall : #S < t) :
    ∃ k < t, vertex t k ∉ S := by
  by_contra! h
  have hs : (range t).image (vertex t) ⊆ S := image_subset_iff.mpr fun i hi =>
    h i (mem_range.mp hi)
  have hc := card_le_card hs
  rw [card_image_of_injOn (vertex_inj t).injOn, card_range] at hc
  omega

/-- Delete a missing vertex of the path. Send every surviving entry
to its endpoint away from that gap. -/
theorem path_capacity {t : ℕ} (ht : 2 ≤ t) (I S : Finset ℕ) (hsmall : #S < t) :
    #((I.image (entry t)).filter fun x => x.primeFactors ⊆ S) ≤ #S := by
  obtain ⟨k,hk,hmiss⟩ := missing_vertex hsmall
  let J := I.filter fun i => (entry t i).primeFactors ⊆ S
  let f := fun i : ℕ => if i ≤ k then i else i-1
  have hmem (i) (hi : i ∈ J) : vertex t (f i) ∈ S := by
    have hd : vertex t (f i) ∣ entry t i := by
      rw [vertex_dvd_entry ht]
      unfold f
      split <;> omega
    exact (mem_filter.mp hi).2
      ((vertex_prime _ _).mem_primeFactors hd (entry_pos _ _).ne')
  have hskip (i) (hi : i ∈ J) : f i ≠ k := fun he => hmiss (he ▸ hmem i hi)
  rw [filter_image]
  apply card_image_le.trans
  change #J ≤ #S
  refine card_le_card_of_injOn (fun i => vertex t (f i)) (fun i hi => hmem i hi) ?_
  intro i hi j hj he
  have he' := vertex_inj t he
  have hne := hskip i hi
  unfold f at he' hne
  split_ifs at * <;> omega

theorem Fits.lower {n t : ℕ} (h : Fits n t) (ht : 2 ≤ t) : t ≤ value n := by
  by_contra! hsmall
  let I := range (n.primeCounting + 1)
  let A := I.image (entry t)
  have hA : A ⊆ Icc 1 n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨entry_pos _ _, h.entry_le ht (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  have hc : #A = n.primeCounting + 1 := by
    change #(I.image (entry t)) = _
    rw [card_image_of_injOn (entry_inj ht).injOn, card_range]
  obtain ⟨S,hS,_,hmore⟩ := good_value n A hA hc
  have hcap := path_capacity ht I S (hS.trans_lt hsmall)
  exact (hS ▸ hcap : #((A.filter fun x => x.primeFactors ⊆ S)) ≤ value n).not_gt hmore

end PrimeSupport
