import CornerTracks

/-! Glue all local bijections into a single permutation. Every channel
apart from the two corners reverses order, so there is no free choice there. -/
namespace IncCycles.Placement

section FiniteOrder
variable {α β : Type*} [LinearOrder α] [Fintype α] [LinearOrder β] [Fintype β]

def opposite (h : Fintype.card α = Fintype.card β) : α ≃ β :=
  (monoEquivOfFin α rfl).symm.toEquiv.trans
    (Fin.revPerm.trans (monoEquivOfFin β h.symm).toEquiv)

theorem opposite_anti (h : Fintype.card α = Fintype.card β) :
    StrictAnti (opposite h) := by
  intro x y hxy
  exact (monoEquivOfFin β h.symm).strictMono
    (Fin.rev_lt_rev.mpr ((monoEquivOfFin α rfl).symm.strictMono hxy))

omit [Fintype β] in
theorem anti_twice {e : α ≃ β} {f : β ≃ α} (he : StrictAnti e) (hf : StrictAnti f)
    (x : α) : f (e x) = x := by
  let t := monoEquivOfFin α rfl
  let g := fun i => t.symm (f (e (t i)))
  have hg : StrictMono g := fun _ _ h => t.symm.strictMono (hf (he (t.strictMono h)))
  have eq : g = id := le_antisymm hg.le_id hg.id_le
  have a := congrFun eq (t.symm x)
  dsimp only [g,id] at a
  rw [t.apply_symm_apply] at a
  exact t.symm.injective a

omit [Fintype β] in
theorem anti_unique {e f : α ≃ β} (he : StrictAnti e) (hf : StrictAnti f) :
    e = f := by
  have h : StrictAnti f.symm := by
    intro x y hxy
    apply hf.lt_iff_gt.mp
    rw [f.apply_symm_apply,f.apply_symm_apply]
    exact hxy
  exact Equiv.ext fun x => f.symm_apply_eq.mp (anti_twice he h x)

end FiniteOrder

variable {α : Type*} {l : α → Role} {a : Shape} {d : Bool}

abbrev Wire (l : α → Role) := ∀ b, Fiber l b ≃ Fiber l (mate b)

def route (w : Wire l) (x : α) : α := (w _ ⟨x,rfl⟩).val

theorem route_at (w : Wire l) {b : Band} (x : Fiber l b) :
    route w x.val = (w b x).val := by
  rcases x with ⟨x,rfl⟩
  rfl

theorem route_band (w : Wire l) (x : α) : band (l (route w x)) = mate (band (l x)) :=
  (w _ ⟨x,rfl⟩).property

theorem route_injective (w : Wire l) : Function.Injective (route w) := by
  intro x y eq
  have h : band (l y) = band (l x) := by
    apply mate_inj
    rw [← route_band w,← route_band w,eq]
  let u : Fiber l (band (l x)) := ⟨x,rfl⟩
  let v : Fiber l (band (l x)) := ⟨y,h⟩
  change route w u.val = route w v.val at eq
  rw [route_at,route_at] at eq
  exact congrArg Subtype.val ((w _).injective (Subtype.ext eq : w _ u = w _ v))

variable [Fintype α] [LinearOrder α]

noncomputable def join (w : Wire l) : Equiv.Perm α :=
  Equiv.ofBijective (route w) ⟨route_injective w,Finite.injective_iff_surjective.mp
    (route_injective w)⟩

def wiring (hs : Sized d a l) (e : Fiber l .W ≃ Fiber l .V) : Wire l
  | .W => e
  | .V => e.symm
  | b => opposite (hs.equal b)

variable {e : Fiber l .W ≃ Fiber l .V}

theorem return_wire (hs : Sized d a l) (e : Fiber l .W ≃ Fiber l .V)
    (b : Band) (hb : tri b = false) (x : Fiber l b) :
    (wiring hs e (mate b) (wiring hs e b x)).val = x.val := by
  cases b with
  | W => exact congrArg Subtype.val (e.symm_apply_apply x)
  | V => exact congrArg Subtype.val (e.apply_symm_apply x)
  | H => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .H))
      (opposite_anti (hs.equal .H)) x)
  | K => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .K))
      (opposite_anti (hs.equal .K)) x)
  | P => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .P))
      (opposite_anti (hs.equal .PT)) x)
  | PT => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .PT))
      (opposite_anti (hs.equal .P)) x)
  | Q => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .Q))
      (opposite_anti (hs.equal .QT)) x)
  | QT => exact congrArg Subtype.val (anti_twice (opposite_anti (hs.equal .QT))
      (opposite_anti (hs.equal .Q)) x)
  | _ => contradiction

theorem wiring_links (hs : Sized d a l) (he : Good (bot l) (tail l) e) :
    Links l (join (wiring hs e)) := by
  let w := wiring hs e
  have back (x : α) (ht : tri (band (l x)) = false) : route w (route w x) = x := by
    let u : Fiber l (band (l x)) := ⟨x,rfl⟩
    change route w (route w u.val) = u.val
    rw [route_at,route_at]
    exact return_wire hs e _ ht u
  have no (x : α) (hx : l x = .Y) (hy : l (route w x) = .T) : False := by
    let u : Fiber l .W := ⟨x,by rw [hx]; rfl⟩
    change l (route w u.val) = .T at hy
    rw [route_at] at hy
    exact he.apart u hy hx
  refine ⟨fun x => ⟨route_band w x,fun h => no x h.1 h.2,?_⟩,back⟩
  rintro ⟨hx,hy⟩
  exact no (route w x) hy (by rw [back x (by rw [hx]; rfl),hx])

theorem wiring_restrict (hs : Sized d a l) (he : Good (bot l) (tail l) e) (b : Band) :
    (wiring_links hs he).restrict b = wiring hs e b :=
  Equiv.ext fun x => Subtype.ext (route_at _ x)

structure Local (l : α → Role) (σ : Equiv.Perm α) : Prop where
  links : Links l σ
  down : ∀ b, b ≠ .W → b ≠ .V → StrictAnti (links.restrict b)
  good : Good (bot l) (tail l) (links.restrict .W)

theorem wiring_local (hs : Sized d a l) (he : Good (bot l) (tail l) e) :
    Local l (join (wiring hs e)) := by
  refine ⟨wiring_links hs he,?_,?_⟩
  · intro b hw hv
    rw [wiring_restrict hs he]
    suffices h : wiring hs e b = opposite (hs.equal b) by rw [h]; exact opposite_anti _
    cases b <;> first | contradiction | rfl
  · rw [wiring_restrict hs he]
    exact he

end IncCycles.Placement
