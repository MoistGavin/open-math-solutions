import Wiring

/-! A corner choice determines all entries. Conversely the corner in
every avoiding linked permutation satisfies the local conditions. -/
namespace IncCycles.Placement
open Grid
variable {α : Type*} [Fintype α] [LinearOrder α] {d : Bool} {l : α → Role}
    {a : Shape} {σ τ : Equiv.Perm α}

omit [Fintype α] [LinearOrder α] in
theorem Links.inv (s : Links l σ) : s.restrict .V = (s.restrict .W).symm := by
  apply Equiv.ext
  intro x
  apply (s.restrict .W).eq_symm_apply.mpr
  exact Subtype.ext (s.back x (by rw [x.property]; rfl))

theorem Local.unique (f : Local l σ) (g : Local l τ)
    (e : f.links.restrict .W = g.links.restrict .W) : σ = τ := by
  have eq (b : Band) : f.links.restrict b = g.links.restrict b := by
    by_cases hw : b = .W
    · subst b; exact e
    by_cases hv : b = .V
    · subst b; rw [f.links.inv,g.links.inv,e]
    exact anti_unique (f.down b hw hv) (g.down b hw hv)
  apply Equiv.ext
  intro x
  exact congrArg Subtype.val (Equiv.congr_fun (eq (band (l x))) ⟨x,rfl⟩)

noncomputable def localEquiv (o : Layout d l) (hs : Sized d a l) :
    {σ : Equiv.Perm α // Local l σ} ≃ Corner a.p a.q a.z := by
  refine Equiv.trans ?_ (tracks o hs).equivalence
  apply Equiv.ofBijective (fun u => ⟨u.property.links.restrict .W,u.property.good⟩)
  constructor
  · intro u v h
    exact Subtype.ext (u.property.unique v.property (congrArg Subtype.val h))
  · rintro ⟨e,he⟩
    exact ⟨⟨_,wiring_local hs he⟩,Subtype.ext (wiring_restrict hs he .W)⟩

omit [Fintype α] in
theorem Layout.tests (o : Layout d l) (s : Links l σ) (ha : Avoids σ) :
    Tests (level d l) σ (base d) (more d) (corner d) (peak d) := by
  cases d
  · exact ((one_iff (o.frame s)).mp ha).1
  · exact (two_iff (o.frame s)).mp ha

omit [Fintype α] in
theorem Layout.in_corner (o : Layout d l) (s : Links l σ) (x : α) :
    cell (level d l) σ x ∈ corner d ↔ band (l x) = .W :=
  (edge_table d _ _ (o.active x) (o.active _) (s.step x)).2.2.2.1

omit [Fintype α] in
theorem Layout.in_transpose (o : Layout d l) (s : Links l σ) (x : α) :
    cell (level d l) σ x ∈ (corner d).map Prod.swap ↔ band (l x) = .V :=
  (edge_table d _ _ (o.active x) (o.active _) (s.step x)).2.2.2.2.1

omit [Fintype α] in
theorem Layout.peaks (o : Layout d l) (s : Links l σ) (x : α) :
    (cell (level d l) σ x = peak d ↔ l x = .L ∧ l (σ x) = .R) ∧
    (cell (level d l) σ x = (peak d).swap ↔ l x = .R ∧ l (σ x) = .L) :=
  (edge_table d _ _ (o.active x) (o.active _) (s.step x)).2.2.2.2.2

omit [Fintype α] in
private theorem descending (o : Layout d l) (s : Links l σ) (ha : Avoids σ)
    {x y : α} (h : x < y) (h₁ : l x = l y) (h₂ : l (σ x) = l (σ y))
    (h₃ : ¬(l x = .L ∧ l (σ x) = .R)) (h₄ : ¬(l x = .R ∧ l (σ x) = .L)) :
    σ y < σ x := by
  apply lt_of_le_of_ne _ (σ.injective.ne h.ne')
  apply le_of_not_gt
  intro hy
  have he : cell (level d l) σ x = cell (level d l) σ y := by
    simp only [cell,level,h₁,h₂]
  rcases (o.tests s ha).down x y h hy he with k|k
  · exact h₃ ((o.peaks s x).1.mp k)
  · exact h₄ ((o.peaks s x).2.mp k)

omit [Fintype α] in
theorem necessary (o : Layout d l) (s : Links l σ) (ha : Avoids σ) :
    Local l σ := by
  refine ⟨s,?_,⟨?_,?_,?_,?_⟩⟩
  · intro b hw hv x y h
    have soloRole : ∀ u v, band u ≠ .W → band u ≠ .V → band u = band v → u = v := by decide
    have hm : mate b ≠ .W ∧ mate b ≠ .V := by
      constructor
      · exact mt (mate_inj (a₂ := .V)) hv
      · exact mt (mate_inj (a₂ := .W)) hw
    apply descending o s ha (show x.val < y.val from h)
    · apply soloRole <;> rw [x.property] <;> first | assumption | exact y.property.symm
    · apply soloRole <;> rw [(s.step _).1,x.property]
      · exact hm.1
      · exact hm.2
      · rw [(s.step _).1,y.property]
    · exact fun hx => hw (x.property.symm.trans (congrArg band hx.1))
    · exact fun hx => hv (x.property.symm.trans (congrArg band hx.1))
  · intro x hp hq
    exact (s.step x).2.1 ⟨hq,hp⟩
  · intro x y hx hy hxy
    change l (σ x.val) = .T at hx
    change l (σ y.val) = .T at hy
    have hw (u : Fiber l .W) (h : l (σ u.val) = .T) : l u.val = .L :=
      ((west_iff _).mp u.property).resolve_right fun t => (s.step u).2.1 ⟨t,h⟩
    exact descending o s ha (show x.val < y.val from hxy)
      ((hw x hx).trans (hw y hy).symm) (hx.trans hy.symm) (by simp [hx]) (by simp [hx])
  · intro x y hx hy hxy
    have ht (u : Fiber l .W) (h : l u.val = .Y) : l (σ u.val) = .R := by
      have he := s.step u
      rw [h] at he
      exact (show ∀ v, edge .Y v → v = .R by decide) _ he
    change l x.val = .Y at hx
    change l y.val = .Y at hy
    exact descending o s ha (show x.val < y.val from hxy) (hx.trans hy.symm)
      ((ht x hx).trans (ht y hy).symm) (by simp [hx]) (by simp [hx])
  · intro x y z
    exact ha x y z

end IncCycles.Placement
