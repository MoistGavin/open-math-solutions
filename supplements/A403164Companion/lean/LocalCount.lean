import LocalEquiv

/-! Reconstructed permutations pass both corner tests and every cell
test, giving the exact cardinality for each valid ordered layout. -/
namespace IncCycles.Placement
open Grid
variable {α : Type*} [LinearOrder α] {d : Bool} {l : α → Role}
    {a : Shape} {σ : Equiv.Perm α}

private theorem west_peak (o : Layout d l) (f : Local l σ) (x y : α)
    (h : x < y) (k : σ x < σ y) (he : cell (level d l) σ x = cell (level d l) σ y)
    (hw : band (l x) = .W) : cell (level d l) σ x = peak d := by
  have eq : l x = l y := by rw [← o.recover f.links x,← o.recover f.links y,he]
  have hw' := (congrArg band eq).symm.trans hw
  have eh : l (σ x) = l (σ y) := by
    have hs (z : α) (hz : band (l z) = .W) :
        cell (level d l) σ (σ z) = (cell (level d l) σ z).swap := by
      simp only [cell,f.links.back z (by rw [hz]; rfl),Prod.swap_prod_mk]
    rw [← o.recover f.links (σ x),← o.recover f.links (σ y),hs x hw,hs y hw',he]
  let u : Fiber l .W := ⟨x,hw⟩
  let v : Fiber l .W := ⟨y,hw'⟩
  apply (o.peaks f.links x).1.mpr
  constructor
  · apply ((west_iff _).mp hw).resolve_right
    intro ht
    exact k.not_gt (f.good.right u v ht (eq.symm.trans ht) h)
  · have hv : band (l (σ x)) = .V := by rw [(f.links.step x).1,hw]; rfl
    apply ((east_iff _).mp hv).resolve_left
    intro ht
    exact k.not_gt (f.good.bottom u v ht (eh.symm.trans ht) h)

theorem Local.tests (f : Local l σ) (o : Layout d l) :
    Tests (level d l) σ (base d) (more d) (corner d) (peak d) := by
  have rev (x : α) (h : band (l x) = .V) : σ (σ x) = x :=
    f.links.back _ (by rw [h]; rfl)
  have west (x : α) (h : band (l x) = .V) : band (l (σ x)) = .W := by
    rw [(f.links.step _).1,h]; rfl
  refine ⟨fun x => (edge_table d _ _ (o.active x) (o.active _) (f.links.step x)).2.1,
    ?_,?_,?_⟩
  · intro x y h k he
    have eq : l x = l y := by rw [← o.recover f.links x,← o.recover f.links y,he]
    by_cases hw : band (l x) = .W
    · exact .inl (west_peak o f x y h k he hw)
    by_cases hv : band (l x) = .V
    · right
      have hv' := (congrArg band eq).symm.trans hv
      have tr (z : α) (hz : band (l z) = .V) :
          cell (level d l) σ (σ z) = (cell (level d l) σ z).swap := by
        simp [cell,rev z hz]
      have e := west_peak o f (σ x) (σ y) k (by rw [rev x hv,rev y hv']; exact h)
        (by rw [tr x hv,tr y hv',he]) (west x hv)
      rw [tr x hv] at e
      exact (congrArg Prod.swap e : (cell (level d l) σ x).swap.swap = _)
    have h' : (⟨x,rfl⟩ : Fiber l (band (l x))) < ⟨y,(congrArg band eq).symm⟩ := h
    exact (k.not_gt (f.down _ hw hv h')).elim
  · intro x y z hx hy hz
    exact f.good.avoids ⟨x,(o.in_corner f.links _).mp hx⟩
      ⟨y,(o.in_corner f.links _).mp hy⟩ ⟨z,(o.in_corner f.links _).mp hz⟩
  · intro x y z hx hy hz h k h' k'
    have ex := (o.in_transpose f.links _).mp hx
    have ey := (o.in_transpose f.links _).mp hy
    have ez := (o.in_transpose f.links _).mp hz
    have a : σ (σ x) < σ (σ y) := by rw [rev x ex,rev y ey]; exact h
    have b : σ (σ y) < σ (σ z) := by rw [rev y ey,rev z ez]; exact k
    exact f.good.avoids ⟨σ x,west _ ex⟩ ⟨σ y,west _ ey⟩ ⟨σ z,west _ ez⟩ h' k' a b

variable [Fintype α]

private theorem single_missing (o : Layout false l) (s : Links l σ)
    (hs : Sized false a l) (v : Valid false a) :
    Missing (level false l) σ (0,4) ∨ Missing (level false l) σ (2,6) := by
  have tr (x : α) (c : Cell) (hc : c ∉ one) (h : cell (level false l) σ x = c) :
      cell (level false l) σ (σ x) = c.swap := by
    have hb := ((o.frame s).off x (by rw [h]; exact hc)).1
    rw [← h]
    simp [cell,hb]
  rcases (v rfl).2.2 with hp|hq
  · have hn (x : α) (h : cell (level false l) σ x = (4,0)) : False :=
      occ_zero.mp ((hs .T).trans hp) x (by rw [← o.recover s x,h]; rfl)
    exact .inl fun x => ⟨fun h => hn _ (tr x (0,4) (by decide) h),hn _⟩
  · have hn (x : α) (h : cell (level false l) σ x = (2,6)) : False :=
      occ_zero.mp ((hs .Y).trans hq) x (by rw [← o.recover s x,h]; rfl)
    exact .inr fun x => ⟨hn x,fun h => hn _ (tr x (6,2) (by decide) h)⟩

theorem sufficient (o : Layout d l) (hs : Sized d a l) (v : Valid d a)
    (f : Local l σ) : Avoids σ := by
  cases d
  · exact (one_iff (o.frame f.links)).mpr ⟨f.tests o,single_missing o f.links hs v⟩
  · exact (two_iff (o.frame f.links)).mpr (f.tests o)

theorem local_iff (o : Layout d l) (hs : Sized d a l) (v : Valid d a) :
    Matches d σ l ↔ Local l σ :=
  ⟨fun h => necessary h.1 h.2.1 h.2.2,fun f => ⟨o,f.links,sufficient o hs v f⟩⟩

noncomputable def placementEquiv (o : Layout d l) (hs : Sized d a l) (v : Valid d a) :
    {σ : Equiv.Perm α // Matches d σ l} ≃ Corner a.p a.q a.z :=
  (Equiv.subtypeEquiv (Equiv.refl _) (fun _ => local_iff o hs v)).trans (localEquiv o hs)

open scoped Classical

theorem local_count (o : Layout d l) (hs : Sized d a l) (v : Valid d a) :
    Fintype.card {σ : Equiv.Perm α // Matches d σ l} = Corner.K a.p a.q a.z :=
  Fintype.card_congr (placementEquiv o hs v)

end IncCycles.Placement
