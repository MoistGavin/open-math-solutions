import Roles

/-! The role of each position can be read from the gridded permutation.
Conversely a layout carrying a linked permutation supplies its grid frame. -/
namespace IncCycles.Placement
open Grid

variable {α : Type*} [LinearOrder α] {d : Bool} {l : α → Role}
    {σ : Equiv.Perm α} {r : α → ℕ}

def level (d : Bool) (l : α → Role) (x : α) := (row d (l x)).val

structure Layout (d : Bool) (l : α → Role) : Prop where
  ordered : Monotone (level d l)
  active : ∀ x, live d (l x)
  labels : ∀ u, live d u → tri (band u) → ∃! x, l x = u

structure Links (l : α → Role) (σ : Equiv.Perm α) : Prop where
  step : ∀ x, edge (l x) (l (σ x))
  back : ∀ x, tri (band (l x)) = false → σ (σ x) = x

def Matches (d : Bool) (σ : Equiv.Perm α) (l : α → Role) : Prop :=
  Layout d l ∧ Links l σ ∧ Avoids σ

theorem Layout.less (o : Layout d l) {x y : α} (h : row d (l x) < row d (l y)) :
    x < y := lt_of_not_ge fun k => (not_le_of_gt (show level d l x < level d l y from h))
      (o.ordered k)

theorem Layout.unique (o : Layout d l) {x y : α} (ht : tri (band (l x)))
    (h : l x = l y) : x = y :=
  (o.labels _ (o.active x) ht).unique rfl h.symm

omit [LinearOrder α] in
theorem Links.spin_eq (s : Links l σ) (x : α) (ht : tri (band (l x))) :
    l (σ x) = spin (l x) := spin_edge _ _ ht (s.step x)

theorem Layout.recover (o : Layout d l) (s : Links l σ) (x : α) :
    read d (cell (level d l) σ x) = l x :=
  (edge_table d _ _ (o.active x) (o.active _) (s.step x)).1

theorem Layout.base_iff (o : Layout d l) (s : Links l σ) (x : α) :
    cell (level d l) σ x ∈ base d ↔ tri (band (l x)) :=
  (edge_table d _ _ (o.active x) (o.active _) (s.step x)).2.2.1

theorem Layout.frame (o : Layout d l) (s : Links l σ) :
    Frame (level d l) σ (base d) (size d) := by
  refine ⟨o.ordered,?_,?_,?_⟩
  · intro v hv
    obtain ⟨hu,_,ht,he,_⟩ := read_table d v (List.mem_append.mpr (.inl hv))
    obtain ⟨x,hx,_⟩ := o.labels _ hu (ht.mp hv)
    refine ⟨x,?_⟩
    change rc d (l x) (l (σ x)) = v
    rw [s.spin_eq x (hx ▸ ht.mp hv),hx,he hv]
  · intro i j hi e
    apply o.unique ((o.base_iff s i).mp hi)
    rw [← o.recover s i,← o.recover s j,e]
  · intro i hi
    have hn : tri (band (l i)) = false :=
      Bool.eq_false_iff.mpr (mt (o.base_iff s i).mpr hi)
    have hn' : tri (band (l (σ i))) = false := by
      rw [(s.step i).1]
      exact (show ∀ b, tri (mate b) = tri b by decide) _ |>.trans hn
    have even (x : α) (h : tri (band (l x)) = false) :
        ∃ a : Fin (size d+1), level d l x = 2*a.val := by
      obtain ⟨he,hl,_⟩ := role_table d _ (o.active x)
      have hne := mt he.mp (Bool.eq_false_iff.mp h)
      exact ⟨⟨(row d (l x)).val/2,by omega⟩,by unfold level; dsimp; omega⟩
    obtain ⟨a,ha⟩ := even i hn
    obtain ⟨b,hb⟩ := even (σ i) hn'
    exact ⟨s.back i hn,a,b,Prod.ext ha hb⟩

theorem base_next : ∀ d, ∀ a ∈ base d, ∀ b ∈ base d,
    a.2 = b.1 → edge (read d a) (read d b) := by decide

theorem from_frame (f : Frame r σ (base d) (size d))
    (hall : ∀ x, cell r σ x ∈ base d ++ more d) (ha : Avoids σ) :
    Matches d σ (fun x => read d (cell r σ x)) := by
  let l := fun x => read d (cell r σ x)
  have eq : level d l = r := funext fun x => (read_table d _ (hall x)).2.1
  have marked (x : α) (h : cell r σ x ∈ base d) : cell r σ (σ x) ∈ base d := by
    by_contra hn
    obtain ⟨_,a,_,he⟩ := f.off _ hn
    have odd : ∀ e, ∀ v ∈ base e, v.2 % 2 = 1 := by decide
    have ho : r (σ x) % 2 = 1 := odd _ _ h
    have hx : r (σ x) = 2*a.val := congrArg Prod.fst he
    omega
  refine ⟨⟨eq.symm ▸ f.mono,fun x => (read_table d _ (hall x)).1,?_⟩,⟨?_,?_⟩,ha⟩
  · intro u hu ht
    obtain ⟨x,hx⟩ := f.hit _ ((role_table _ _ hu).2.2.1 ht)
    refine ⟨x,by dsimp only; rw [hx]; exact (prescribed_table _ _ hu ht).1,?_⟩
    intro y hy
    have h := read_table d _ (hall y)
    have hy' := h.2.2.1.mpr (by rw [hy]; exact ht)
    apply f.unique y x hy'
    rw [hx,← hy,h.2.2.2.1 hy']
  · intro x
    by_cases hx : cell r σ x ∈ base d
    · exact base_next _ _ hx _ (marked x hx) rfl
    · rw [show cell r σ (σ x) = (cell r σ x).swap by simp [cell,(f.off x hx).1]]
      exact (read_table d _ (hall x)).2.2.2.2 hx
  · intro x ht
    exact (f.off x (fun h => Bool.eq_false_iff.mp ht
      ((read_table d _ (hall x)).2.2.1.mp h))).1

end IncCycles.Placement
