/-
An asymmetric cut at two primes whose product exceeds n.
Each fibre of a prime from the upper tail can involve only primes
from the initial, smaller segment in addition to its own prime.
-/
import PrimeSupport
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
namespace PrimeSupport
open Finset

/-- Either a selected a-set leaves only light total load outside it,
or some b-set has total load strictly greater than a+b. -/
theorem select_loads (H : Finset ℕ) (w : ℕ → ℕ) {a b : ℕ}
    (hab : a < b) (hb : b ≤ #H) :
    (∃ U ⊆ H, #U = a ∧ ∑ p ∈ H \ U, w p ≤ #H - a) ∨
    (∃ V ⊆ H, #V = b ∧ a+b < ∑ p ∈ V, w p) := by
  let G := H.filter fun p => 2 ≤ w p
  have hG : G ⊆ H := filter_subset _ _
  have light (V : Finset ℕ) (hGV : G ⊆ V) (hVH : V ⊆ H) :
      ∑ p ∈ H \ V, w p ≤ #H - #V := by
    rw [← card_sdiff_of_subset hVH]
    have hl : ∀ p ∈ H \ V, w p ≤ 1 := by
      intro p hp
      obtain ⟨hpH,hpV⟩ := mem_sdiff.mp hp
      by_contra! h
      exact hpV (hGV (mem_filter.mpr ⟨hpH,h⟩))
    simpa using sum_le_card_nsmul (H \ V) w 1 hl
  have heavy (U : Finset ℕ) (hUG : U ⊆ G) :
      2 * #U ≤ ∑ p ∈ U, w p := by
    simpa [Nat.mul_comm] using
      card_nsmul_le_sum U w 2 fun p hp => (mem_filter.mp (hUG hp)).2
  by_cases ha : #G ≤ a
  · obtain ⟨U,hGU,hUH,hU⟩ := exists_subsuperset_card_eq hG ha (hab.le.trans hb)
    exact .inl ⟨U, hUH, hU, by simpa [hU] using light U hGU hUH⟩
  by_cases hbg : b ≤ #G
  · obtain ⟨V,hVG,hV⟩ := exists_subset_card_eq hbg
    have hv := heavy V hVG
    exact .inr ⟨V,hVG.trans hG,hV,by omega⟩
  obtain ⟨U,hUG,hU⟩ := exists_subset_card_eq (show a ≤ #G by omega)
  obtain ⟨V,hGV,hVH,hV⟩ := exists_subsuperset_card_eq hG (by omega) hb
  have hUH := hUG.trans hG
  by_cases hw : ∑ p ∈ H \ U, w p ≤ #H - a
  · exact .inl ⟨U,hUH,hU,hw⟩
  right
  refine ⟨V,hVH,hV,?_⟩
  have hu := heavy U hUG
  have hv := light V hGV hVH
  have hsu := sum_sdiff (f := w) hUH
  have hsv := sum_sdiff (f := w) hVH
  omega

/-- At most one prime factor can be in the high tail.  In fact all
other factors have index strictly smaller than a. -/
theorem other_small {n a b x p q : ℕ} (hlarge : n < P a * P b)
    (hx : x ≤ n) (hp : p ∈ x.primeFactors) (hbp : P b ≤ p)
    (hq : q ∈ x.primeFactors) (hne : q ≠ p) : q < P a := by
  obtain ⟨hpp,hpx,h0⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hpq,hqx,_⟩ := Nat.mem_primeFactors.mp hq
  have hdvd := ((Nat.coprime_primes hpq hpp).mpr hne).mul_dvd_of_dvd_of_dvd hqx hpx
  have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) hdvd).trans hx
  by_contra! haq
  exact hlarge.not_ge ((Nat.mul_le_mul haq hbp).trans hle)

theorem cut_upper {n a b : ℕ} (hab : a < b) (hlarge : n < P a * P b)
    (hcount : 2*b ≤ n.primeCounting) : Good n (a+b) := by
  intro A hA hcard
  let B := (P b).primesBelow
  let L := (P a).primesBelow
  let H := n.primesLE \ B
  have hB : #B = b := by
    change #(P b).primesBelow = b
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.primeCounting'_nth_eq b
  have hL : #L = a := by
    change #(P a).primesBelow = a
    rw [Nat.primesBelow_card_eq_primeCounting']
    exact Nat.primeCounting'_nth_eq a
  have hb : P b ≤ n := (P_le_iff b n).mpr (by omega)
  have hBsub : B ⊆ n.primesLE := by
    intro q hq
    obtain ⟨hlt,hp⟩ := Nat.mem_primesBelow.mp hq
    exact Nat.mem_primesLE.mpr ⟨hlt.le.trans hb,hp⟩
  have hLsub : L ⊆ B := Nat.primesBelow_mono (monoP hab).le
  have hH : #H = n.primeCounting - b := by
    dsimp [H]
    rw [card_sdiff_of_subset hBsub, Nat.primesLE_card_eq_primeCounting, hB]
  have high (p) (hp : p ∈ H) : P b ≤ p := by
    obtain ⟨hpN,hnot⟩ := mem_sdiff.mp hp
    exact le_of_not_gt fun ht =>
      hnot (Nat.mem_primesBelow.mpr ⟨ht,(Nat.mem_primesLE.mp hpN).2⟩)
  have primeUnion {W T : Finset ℕ} (hw : W ⊆ B) (ht : T ⊆ H) :
      ∀ p ∈ W ∪ T, Nat.Prime p := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact (Nat.mem_primesBelow.mp (hw h)).2
    · exact (Nat.mem_primesLE.mp (mem_sdiff.mp (ht h)).1).2
  have disj {W T : Finset ℕ} (hw : W ⊆ B) (ht : T ⊆ H) : Disjoint W T :=
    disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp (ht hq)).2 (hw hp)
  let F := fun p => A.filter fun x => p ∈ x.primeFactors
  have fibre_card (T : Finset ℕ) (ht : T ⊆ H) :
      #(T.biUnion F) = ∑ p ∈ T, #(F p) := by
    apply card_biUnion
    intro p hp q hq hpq
    refine disjoint_left.mpr ?_
    intro x hxp hxq
    obtain ⟨hx,hpf⟩ := mem_filter.mp hxp
    have hqf := (mem_filter.mp hxq).2
    have hs := other_small hlarge (mem_Icc.mp (hA hx)).2 hpf (high p (ht hp)) hqf hpq.symm
    exact hs.not_ge ((monoP hab).le.trans (high q (ht hq)))
  rcases select_loads H (fun p => #(F p)) hab (by omega) with
    ⟨U,hU,hu,hs⟩ | ⟨V,hV,hv,hs⟩
  · refine ⟨B ∪ U, ?_, primeUnion (Subset.refl B) hU, ?_⟩
    · rw [card_union_of_disjoint (disj (Subset.refl B) hU), hB, hu, Nat.add_comm]
    have sub : A \ ((H \ U).biUnion F) ⊆ A.filter (fun x => x.primeFactors ⊆ B ∪ U) := by
      intro x hx
      obtain ⟨hxA,hxout⟩ := mem_sdiff.mp hx
      refine mem_filter.mpr ⟨hxA,?_⟩
      intro p hp
      by_contra hmiss
      have hn := mt mem_union.mpr hmiss
      have hpn : p ∈ n.primesLE := Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Icc.mp (hA hxA)).2,
          Nat.prime_of_mem_primeFactors hp⟩
      exact hxout (mem_biUnion.mpr ⟨p,mem_sdiff.mpr
        ⟨mem_sdiff.mpr ⟨hpn,fun h => hn (.inl h)⟩,fun h => hn (.inr h)⟩,
        mem_filter.mpr ⟨hxA,hp⟩⟩)
    apply lt_of_lt_of_le _ (card_le_card sub)
    have hsize := card_le_card_sdiff_add_card (s := A) (t := (H \ U).biUnion F)
    rw [fibre_card _ sdiff_subset] at hsize
    omega
  · refine ⟨L ∪ V, ?_, primeUnion hLsub hV, ?_⟩
    · rw [card_union_of_disjoint (disj hLsub hV), hL, hv]
    rw [← fibre_card _ hV] at hs
    apply lt_of_lt_of_le hs
    apply card_le_card
    intro x hx
    obtain ⟨p,hp,hxp⟩ := mem_biUnion.mp hx
    obtain ⟨hxA,hpf⟩ := mem_filter.mp hxp
    refine mem_filter.mpr ⟨hxA,?_⟩
    intro q hq
    by_cases he : q = p
    · exact mem_union.mpr (.inr (he.symm ▸ hp))
    have hl := other_small hlarge (mem_Icc.mp (hA hxA)).2 hpf (high p (hV hp)) hq he
    exact mem_union.mpr (.inl (Nat.mem_primesBelow.mpr ⟨hl,Nat.prime_of_mem_primeFactors hq⟩))

end PrimeSupport
