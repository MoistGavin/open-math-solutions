/-
The one-dimensional part of the proof of OEIS A403080.
Positions on every diagonal line are numbered from zero.
-/
import Mathlib.Tactic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
namespace DiagonalDimers
open Finset

abbrev Boundary := Finset (ℕ × ℕ)

/-- Counts of incoming and outgoing grid edges at a position on a line. -/
def holes (L R : Boundary) (x : ℕ) :=
  #{e ∈ L | e.2 = x} + #{e ∈ R | e.1 = x}

/-- The edge counted by d(x) joins positions x-1 and x. At every cell,
exactly one diagonal edge or grid edge must be incident. Outside the
line all counts must vanish. -/
def Fits (w : ℕ) (h d : ℕ → ℕ) : Prop :=
  d 0 = 0 ∧ ∀ x, d x + d (x+1) + h x = if x < w then 1 else 0

def Line (w : ℕ) (L R : Boundary) (d : ℕ → ℕ) : Prop := Fits w (holes L R) d

def spike (u x : ℕ) := if u = x then 1 else 0

@[simp] theorem no_holes : holes ∅ ∅ = fun _ => 0 := by
  funext x
  simp [holes]

@[simp] theorem left_hole (a u : ℕ) : holes {(a,u)} ∅ = spike u := by
  funext x
  simp [holes, card_filter, spike, -sum_boole]

@[simp] theorem right_hole (u a : ℕ) : holes ∅ {(u,a)} = spike u := by
  funext x
  simp [holes, card_filter, spike, -sum_boole]

@[simp] theorem pair_holes (a u v b : ℕ) :
    holes {(a,u)} {(v,b)} = fun x => spike u x + spike v x := by
  funext x
  simp [holes, card_filter, spike, -sum_boole]

theorem Fits.unique {w : ℕ} {h d d' : ℕ → ℕ} (H : Fits w h d) (H' : Fits w h d') :
    d = d' := by
  funext i
  induction i with
  | zero => exact H.1.trans H'.1.symm
  | succ i ih =>
    have := (H.2 i).trans (H'.2 i).symm
    omega

theorem Fits.stop {w : ℕ} {h d : ℕ → ℕ} (H : Fits w h d) {x : ℕ} (hx : w ≤ x) :
    d x = 0 := by
  have m := H.2 x
  rw [if_neg (by omega)] at m
  omega

theorem shift_sum (d : ℕ → ℕ) (w : ℕ) (h : d 0 = d w) :
    ∑ x ∈ range w, d (x+1) = ∑ x ∈ range w, d x := by
  have m := sum_range_succ' d w
  rw [sum_range_succ, h] at m
  omega

theorem line_total {w : ℕ} {L R : Boundary} {d : ℕ → ℕ}
    (H : Line w L R d)
    (hl : ∀ e ∈ L, e.2 < w) (hr : ∀ e ∈ R, e.1 < w) :
    2 * (∑ x ∈ range w, d x) + L.card + R.card = w := by
  have hl' : Set.MapsTo Prod.snd (↑L : Set (ℕ × ℕ)) (↑(range w) : Set ℕ) :=
    fun e he => mem_range.mpr (hl e he)
  have hr' : Set.MapsTo Prod.fst (↑R : Set (ℕ × ℕ)) (↑(range w) : Set ℕ) :=
    fun e he => mem_range.mpr (hr e he)
  have m : ∑ x ∈ range w, (d x + d (x+1) + holes L R x) = w := by
    calc
      _ = ∑ _x ∈ range w, (1:ℕ) := sum_congr rfl fun x hx => by
        rw [H.2 x, if_pos (mem_range.mp hx)]
      _ = w := by simp
  simp only [holes, sum_add_distrib] at m
  rw [← card_eq_sum_card_fiberwise hl', ← card_eq_sum_card_fiberwise hr',
    shift_sum d w (H.1.trans (Fits.stop H (le_refl w)).symm)] at m
  omega

/-- Along an interval free of holes, the diagonal edge indicator alternates. -/
theorem alternating (d : ℕ → ℕ) (l r : ℕ) (hlr : l ≤ r) (hl : d l = 0)
    (hr : d r = 0) (h : ∀ x, l ≤ x → x < r → d x + d (x+1) = 1) :
    (r-l) % 2 = 0 := by
  have claim : ∀ t : ℕ, l + t ≤ r → d (l + t) = t % 2 := by
    intro t
    induction t with
    | zero => simpa using fun _ : l ≤ r => hl
    | succ t ih =>
      intro ht
      have a := h (l+t) (by omega) (by omega)
      have b := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have m := claim (r-l) (by omega)
  rw [Nat.add_sub_of_le hlr, hr] at m
  exact m.symm

theorem single_even {w u : ℕ} {d : ℕ → ℕ} (H : Fits w (spike u) d) (hu : u < w) :
    u % 2 = 0 := by
  have h := H.2 u
  simp only [spike, if_pos hu, if_true] at h
  apply alternating d 0 u (Nat.zero_le u) H.1 (by omega)
  intro x _ hx
  simpa [spike, ne_of_gt hx, hx.trans hu] using H.2 x

/-- On an even line the smaller hole is even and the larger one odd. -/
def Ordered (u v : ℕ) : Prop := u < v ∧ u % 2 = 0 ∧ v % 2 = 1

def Partners (u v : ℕ) : Prop := Ordered u v ∨ Ordered v u

theorem holes_ordered {w u v : ℕ} {d : ℕ → ℕ}
    (H : Fits w (fun x => spike u x + spike v x) d)
    (huv : u ≤ v) (hv : v < w) : Ordered u v := by
  have m := H.2 u
  have k := H.2 v
  simp only [spike, if_true, if_pos (lt_of_le_of_lt huv hv), if_pos hv] at m k
  have hne : u ≠ v := by
    intro he
    rw [if_pos he.symm] at m
    omega
  have h1 := alternating d 0 u (by omega) H.1 (by omega) (by
    intro x _ hx
    simpa [spike, show u ≠ x by omega, show v ≠ x by omega, show x < w by omega]
      using H.2 x)
  have h2 := alternating d (u+1) v (by omega) (by omega) (by omega) (by
    intro x hx hy
    simpa [spike, show u ≠ x by omega, show v ≠ x by omega, hy.trans hv] using H.2 x)
  unfold Ordered
  omega

theorem holes_paired {w u v : ℕ} {d : ℕ → ℕ}
    (H : Fits w (fun x => spike u x + spike v x) d)
    (hu : u < w) (hv : v < w) : Partners u v := by
  rcases le_total u v with h|h
  · exact Or.inl (holes_ordered H h hv)
  · apply Or.inr
    exact holes_ordered (by simpa only [add_comm (spike v _) (spike u _)] using H) h hu

theorem fill_zero {w : ℕ} (hw : w % 2 = 0) : ∃ d, Fits w (fun _ => 0) d := by
  refine ⟨fun x => if x < w then x%2 else 0, ?_, ?_⟩
  · simp
  · intro x
    dsimp only
    split_ifs <;> omega

theorem fill_one {w u : ℕ} (hw : w % 2 = 1) (hu : u < w) (he : u % 2 = 0) :
    ∃ d, Fits w (spike u) d := by
  refine ⟨fun x => if x < w then (if x ≤ u then x % 2 else (x+1) % 2) else 0, ?_, ?_⟩
  · simp
  · intro x
    unfold spike
    dsimp only
    split_ifs <;> omega

theorem fill_ordered {w u v : ℕ} (hw : w % 2 = 0) (hv : v < w) (ho : Ordered u v) :
    ∃ d, Fits w (fun x => spike u x + spike v x) d := by
  unfold Ordered at ho
  refine ⟨fun x => if x < w then (if u < x ∧ x ≤ v then (x+1) % 2 else x % 2) else 0, ?_, ?_⟩
  · simp
  · intro x
    unfold spike
    dsimp only
    split_ifs <;> omega

theorem fill_two {w u v : ℕ} (hw : w % 2 = 0) (hu : u < w) (hv : v < w)
    (hp : Partners u v) : ∃ d, Fits w (fun x => spike u x + spike v x) d := by
  rcases hp with h|h
  · exact fill_ordered hw hv h
  · simpa only [add_comm (spike v _) (spike u _)] using fill_ordered hw hu h

end DiagonalDimers
