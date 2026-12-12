import LabelUnique
import Mathlib.Data.Fintype.Sort

/-! Pairs of transposed cells have equal sizes. The parameters of the
corner and the interleavings are uniquely recoverable from the layout. -/
namespace IncCycles.Placement
open Finset

structure Shape where
  p : ℕ
  q : ℕ
  z : ℕ
  i : ℕ
  j : ℕ
  h : ℕ
  k : ℕ
  deriving DecidableEq

def Valid (d : Bool) (a : Shape) : Prop :=
  d = false → a.i = 0 ∧ a.j = 0 ∧ (a.p = 0 ∨ a.q = 0)

def mass (d : Bool) (a : Shape) : Role → ℕ
  | .L => a.p + a.z
  | .Y => a.q
  | .T => a.p
  | .R => a.q + a.z
  | .H => a.h
  | .K => a.k
  | .P | .PT => a.i
  | .Q | .QT => a.j
  | .A | .B | .C => 1
  | .D | .E | .F => if d then 1 else 0

def width (a : Shape) := a.p + a.q + a.z

variable {α : Type*} [Fintype α] {d : Bool} {l : α → Role} {a : Shape}
    {σ : Equiv.Perm α}

abbrev Fiber (l : α → Role) (b : Band) := {x // band (l x) = b}

def occ (l : α → Role) (u : Role) := (univ.filter (fun x => l x = u)).card

def extract (l : α → Role) : Shape :=
  ⟨occ l .T,occ l .Y,occ l .L - occ l .T,occ l .P,occ l .Q,occ l .H,occ l .K⟩

def Sized (d : Bool) (a : Shape) (l : α → Role) := ∀ u, occ l u = mass d a u

theorem Sized.extract_eq (hs : Sized d a l) : extract l = a := by
  cases a
  simp [extract,hs _,mass]

theorem occ_one {u : Role} : occ l u = 1 ↔ ∃! x, l x = u := by
  classical
  rw [occ,card_eq_one]
  constructor
  · rintro ⟨x,h⟩
    have e (y : α) : l y = u ↔ y = x := by
      simpa using (show y ∈ univ.filter (fun y => l y = u) ↔ y ∈ ({x} : Finset α) by rw [h])
    exact ⟨x,(e x).mpr rfl,fun y => (e y).mp⟩
  · rintro ⟨x,hx,hu⟩
    refine ⟨x,Finset.ext fun y => ?_⟩
    simpa using (show l y = u ↔ y = x from ⟨hu _,fun h => h.symm ▸ hx⟩)

theorem occ_zero {u : Role} : occ l u = 0 ↔ ∀ x, l x ≠ u := by
  simp [occ,card_eq_zero,Finset.ext_iff]

theorem fiber_card (l : α → Role) (b : Band) :
    Fintype.card (Fiber l b) = ∑ u ∈ univ.filter (fun u => band u = b), occ l u := by
  unfold occ Fiber
  rw [Fintype.card_subtype,sum_card_fiberwise_eq_card_filter]
  simp

theorem west (l : α → Role) : Fintype.card (Fiber l .W) = occ l .L + occ l .Y := by
  rw [fiber_card,show univ.filter (fun u => band u = .W) = ({.L,.Y} : Finset Role) by decide]
  simp

theorem east (l : α → Role) : Fintype.card (Fiber l .V) = occ l .T + occ l .R := by
  rw [fiber_card,show univ.filter (fun u => band u = .V) = ({.T,.R} : Finset Role) by decide]
  simp

theorem solo {u : Role} (hw : band u ≠ .W) (hv : band u ≠ .V) :
    Fintype.card (Fiber l (band u)) = occ l u := by
  have he : ∀ r, band r ≠ .W → band r ≠ .V →
      univ.filter (fun t => band t = band r) = ({r} : Finset Role) := by decide
  rw [fiber_card,he _ hw hv,sum_singleton]

def Links.restrict (s : Links l σ) (b : Band) : Fiber l b ≃ Fiber l (mate b) where
  toFun x := ⟨σ x,by rw [(s.step x).1,x.property]⟩
  invFun y := ⟨σ.symm y,by
    apply mate_inj
    rw [← (s.step (σ.symm y)).1,σ.apply_symm_apply,y.property]⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)

theorem Sized.west (hs : Sized d a l) : Fintype.card (Fiber l .W) = width a := by
  rw [Placement.west,hs,hs]
  simp only [mass,width]
  omega

theorem Sized.east (hs : Sized d a l) : Fintype.card (Fiber l .V) = width a := by
  rw [Placement.east,hs,hs]
  simp only [mass,width]
  omega

theorem Sized.equal (hs : Sized d a l) (b : Band) :
    Fintype.card (Fiber l b) = Fintype.card (Fiber l (mate b)) := by
  have aux (u v : Role) (hu : band u ≠ .W) (hu' : band u ≠ .V)
      (hv : band v ≠ .W) (hv' : band v ≠ .V) (he : mass d a u = mass d a v) :
      Fintype.card (Fiber l (band u)) = Fintype.card (Fiber l (band v)) := by
    rw [solo hu hu',solo hv hv',hs,hs,he]
  cases b with
  | W => exact hs.west.trans hs.east.symm
  | V => exact hs.east.trans hs.west.symm
  | H | K => rfl
  | P => exact aux .P .PT (by decide) (by decide) (by decide) (by decide) rfl
  | PT => exact aux .PT .P (by decide) (by decide) (by decide) (by decide) rfl
  | Q => exact aux .Q .QT (by decide) (by decide) (by decide) (by decide) rfl
  | QT => exact aux .QT .Q (by decide) (by decide) (by decide) (by decide) rfl
  | A => exact aux .A .B (by decide) (by decide) (by decide) (by decide) rfl
  | B => exact aux .B .C (by decide) (by decide) (by decide) (by decide) rfl
  | C => exact aux .C .A (by decide) (by decide) (by decide) (by decide) rfl
  | D => exact aux .D .E (by decide) (by decide) (by decide) (by decide) rfl
  | E => exact aux .E .F (by decide) (by decide) (by decide) (by decide) rfl
  | F => exact aux .F .D (by decide) (by decide) (by decide) (by decide) rfl

variable [LinearOrder α]

theorem Layout.inactive (o : Layout d l) {u : Role} (h : live d u = false) :
    occ l u = 0 := occ_zero.mpr fun x e => by
  have hx := o.active x
  rw [e,h] at hx
  contradiction

theorem Layout.sizes (o : Layout d l) (s : Links l σ) : Sized d (extract l) l := by
  have mat (b : Band) := Fintype.card_congr (s.restrict b)
  have eq : occ l .L + occ l .Y = occ l .T + occ l .R := by
    rw [← west,← east]
    exact mat .W
  have le : occ l .T ≤ occ l .L := by
    apply card_le_card_of_injOn σ _ σ.injective.injOn
    intro x hx
    have hx' := (mem_filter.mp hx).2
    have he := s.step x
    rw [hx'] at he
    have e : ∀ v, edge .T v → v = .L := by decide
    exact mem_filter.mpr ⟨mem_univ _,e _ he⟩
  have trans (u v : Role) (hu : band u ≠ .W) (hu' : band u ≠ .V)
      (hv : band v ≠ .W) (hv' : band v ≠ .V) (h : mate (band u) = band v) :
      occ l v = occ l u := by
    rw [← solo hu hu',← solo hv hv',← h]
    exact (mat _).symm
  intro u
  cases u with
  | L | R => simp only [mass,extract]; omega
  | PT => exact trans .P .PT (by decide) (by decide) (by decide) (by decide) rfl
  | QT => exact trans .Q .QT (by decide) (by decide) (by decide) (by decide) rfl
  | A | B | C => exact occ_one.mpr (o.labels _ rfl rfl)
  | D | E | F =>
    cases d
    · exact o.inactive rfl
    · exact occ_one.mpr (o.labels _ rfl rfl)
  | _ => rfl

theorem Layout.valid (o : Layout d l) (s : Links l σ) (ha : Avoids σ) :
    Valid d (extract l) := by
  rintro rfl
  refine ⟨o.inactive (u := .P) rfl,o.inactive (u := .Q) rfl,?_⟩
  rcases Grid.exclusion (o.frame s) ha with h|h
  · left
    apply occ_zero.mpr
    intro x e
    apply (h x).2
    have ht := s.step x
    rw [e] at ht
    have m : ∀ v, edge .T v → v = .L := by decide
    change rc false (l x) (l (σ x)) = _
    rw [e,m _ ht]
    rfl
  · right
    apply occ_zero.mpr
    intro x e
    apply (h x).1
    have ht := s.step x
    rw [e] at ht
    have m : ∀ v, edge .Y v → v = .R := by decide
    change rc false (l x) (l (σ x)) = _
    rw [e,m _ ht]
    rfl

theorem Sized.layout (hs : Sized d a l) (v : Valid d a) (ho : Monotone (level d l)) :
    Layout d l := by
  refine ⟨ho,?_,fun u hu ht => occ_one.mp ((hs _).trans ?_)⟩
  · intro x
    by_contra hn
    have he : mass d a (l x) = 0 := by
      generalize l x = u at hn ⊢
      cases d
      · obtain ⟨hi,hj,_⟩ := v rfl
        cases u <;> simp [live,mass,hi,hj] at hn ⊢
      · cases u <;> simp [live] at hn
    exact occ_zero.mp ((hs _).trans he) x rfl
  · cases d <;> cases u <;> first | rfl | contradiction

end IncCycles.Placement
