import Shape
import CornerPerm

/-! Inside a corner the T roles are the smallest values, while the Y
roles are the final positions. These assertions include the zero-size cases. -/
namespace IncCycles.Placement

private theorem cut {γ : Type*} [Fintype γ] (P : γ → Prop) [DecidablePred P]
    {n k : ℕ} (e : γ ≃ Fin n) (h : Fintype.card {x // P x} = k)
    (lo : ∀ x y, P x → ¬P y → e x < e y) (x : γ) :
    (e x).val < k ↔ P x := by
  constructor
  · intro hx
    by_contra hn
    let f : {x // P x} → Fin (e x).val := fun u => ⟨(e u.val).val,lo _ _ u.property hn⟩
    have inj : Function.Injective f := fun _ _ he =>
      Subtype.ext (e.injective (Fin.ext (congrArg (@Fin.val (e x).val) he)))
    have he := Fintype.card_le_of_injective f inj
    rw [h,Fintype.card_fin] at he
    omega
  · intro hx
    have below (i : Fin ((e x).val+1)) : ∃ y, P y ∧ (e y).val = i.val := by
      obtain ⟨y,hy⟩ := e.surjective ⟨i.val,lt_of_lt_of_le i.isLt (e x).isLt⟩
      have he : (e y).val = i.val := congrArg Fin.val hy
      refine ⟨y,?_,he⟩
      by_contra hn
      have hlt : (e x).val < (e y).val := lo _ _ hx hn
      omega
    choose g hg he using below
    let f : Fin ((e x).val+1) → {x // P x} := fun i => ⟨g i,hg i⟩
    have inj : Function.Injective f := by
      intro i j eq
      have eq' : g i = g j := congrArg Subtype.val eq
      exact Fin.ext ((he i).symm.trans ((congrArg (fun y => (e y).val) eq').trans (he j)))
    have hle := Fintype.card_le_of_injective f inj
    rw [Fintype.card_fin,h] at hle
    exact hle

variable {α : Type*} [Fintype α] {l : α → Role} {a : Shape} {d : Bool}

theorem part_card (l : α → Role) (r : Role) :
    Fintype.card {x : Fiber l (band r) // l x.val = r} = occ l r := by
  let f : {x : Fiber l (band r) // l x.val = r} ≃ {x // l x = r} :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,congrArg band x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr f,Fintype.card_subtype]
  rfl

def bot (l : α → Role) (x : Fiber l .V) := l x.val = .T
def tail (l : α → Role) (x : Fiber l .W) := l x.val = .Y

theorem west_iff (r : Role) : band r = .W ↔ r = .L ∨ r = .Y := by cases r <;> decide
theorem east_iff (r : Role) : band r = .V ↔ r = .T ∨ r = .R := by cases r <;> decide

variable [LinearOrder α]

def tracks (o : Layout d l) (hs : Sized d a l) :
    Tracks (bot l) (tail l) a.p a.q a.z := by
  let w := (monoEquivOfFin (Fiber l .W) hs.west).symm
  let v := (monoEquivOfFin (Fiber l .V) hs.east).symm
  let f := w.toEquiv.trans (Fin.revPerm)
  have rev (x y : Fiber l .W) : f x < f y ↔ y < x :=
    Fin.rev_lt_rev.trans w.lt_iff_lt
  refine ⟨f,v.toEquiv,rev,fun _ _ => v.lt_iff_lt,?_,?_⟩
  · have hc : Fintype.card {x : Fiber l .V // l x.val = .T} = a.p :=
      (part_card l .T).trans (hs .T)
    refine cut (fun x : Fiber l .V => l x.val = .T) v.toEquiv hc ?_
    intro x y hx hy
    have he := ((east_iff _).mp y.property).resolve_left hy
    apply v.strictMono
    exact o.less (by rw [hx,he]; cases d <;> decide)
  · have hc : Fintype.card {x : Fiber l .W // l x.val = .Y} = a.q :=
      (part_card l .Y).trans (hs .Y)
    refine cut (fun x : Fiber l .W => l x.val = .Y) f hc ?_
    intro x y hx hy
    have he := ((west_iff _).mp y.property).resolve_right hy
    exact (rev _ _).mpr (o.less (by rw [he,hx]; cases d <;> decide))

end IncCycles.Placement
