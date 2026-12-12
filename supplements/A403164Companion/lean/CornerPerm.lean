import CornerCount
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
import Mathlib.Data.Fin.Rev

/-! Transport a corner diagram onto any two finite ordered sets with
specified bottom and right parts. -/
namespace IncCycles.Placement
variable {α β : Type*} [LinearOrder α] [LinearOrder β]
  {P : β → Prop} {Q : α → Prop} {p q z : ℕ}

structure Good (P : β → Prop) (Q : α → Prop) (e : α ≃ β) : Prop where
  apart : ∀ x, P (e x) → ¬Q x
  bottom : ∀ x y, P (e x) → P (e y) → x < y → e y < e x
  right : ∀ x y, Q x → Q y → x < y → e y < e x
  avoids : ∀ x y w, x < y → y < w → e x < e y → e y < e w → False

structure Tracks (P : β → Prop) (Q : α → Prop) (p q z : ℕ) where
  col : α ≃ Fin (p+q+z)
  row : β ≃ Fin (p+q+z)
  reverse : ∀ x y, col x < col y ↔ y < x
  upright : ∀ x y, row x < row y ↔ x < y
  bottom : ∀ y, (row y).val < p ↔ P y
  right : ∀ x, (col x).val < q ↔ Q x

namespace Tracks
variable (t : Tracks P Q p q z)

def encode (e : {e : α ≃ β // Good P Q e}) : Corner p q z where
  dot i j := ∃ x, (t.col x).val = i ∧ (t.row (e.val x)).val = j
  cols i := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := t.col.surjective ⟨i,h⟩
      exact ⟨_,x,congrArg Fin.val hx,rfl⟩
    · rintro ⟨_,x,rfl,_⟩
      exact (t.col x).isLt
  rows j := by
    constructor
    · intro h
      obtain ⟨y,hy⟩ := t.row.surjective ⟨j,h⟩
      obtain ⟨x,rfl⟩ := e.val.surjective y
      exact ⟨_,x,rfl,congrArg Fin.val hy⟩
    · rintro ⟨_,x,_,rfl⟩
      exact (t.row (e.val x)).isLt
  col_unique := by
    rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,h,rfl⟩
    obtain rfl := t.col.injective (Fin.ext h)
    rfl
  row_unique := by
    rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,h⟩
    obtain rfl := e.val.injective (t.row.injective (Fin.ext h))
    rfl
  avoid := by
    rintro _ _ _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ ⟨w,rfl,rfl⟩ a b c d
    exact e.property.avoids w y x ((t.reverse _ _).mp b) ((t.reverse _ _).mp a)
      ((t.upright _ _).mp d) ((t.upright _ _).mp c)
  disjoint := by
    rintro _ _ ⟨x,rfl,rfl⟩ hp
    exact Nat.le_of_not_lt fun h => e.property.apart x
      ((t.bottom _).mp hp) ((t.right _).mp h)
  bottom := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ a b h
    apply (t.reverse _ _).mpr
    apply lt_of_not_ge
    intro e'
    rcases e'.eq_or_lt with rfl|hxy
    · exact (lt_irrefl _ h)
    · exact ((t.upright _ _).mp h).not_gt
        (e.property.bottom x y ((t.bottom _).mp a) ((t.bottom _).mp b) hxy)
  right := by
    rintro _ _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,rfl⟩ a b h
    exact (t.upright _ _).mpr (e.property.right y x
      ((t.right _).mp b) ((t.right _).mp a) ((t.reverse _ _).mp h))

theorem good_of_dot (c : Corner p q z) (e : α ≃ β)
    (h : ∀ x, c.dot (t.col x).val (t.row (e x)).val) : Good P Q e := by
  refine ⟨fun x hx hy => (c.disjoint (h x) ((t.bottom _).mpr hx)).not_gt
    ((t.right _).mpr hy),?_,?_,?_⟩
  · intro x y hx hy hxy
    apply lt_of_not_ge
    intro k
    have e' := lt_of_le_of_ne k (e.injective.ne hxy.ne)
    have a := c.bottom (h x) (h y) ((t.bottom _).mpr hx) ((t.bottom _).mpr hy)
      ((t.upright _ _).mpr e')
    exact hxy.not_gt ((t.reverse _ _).mp a)
  · intro x y hx hy hxy
    exact (t.upright _ _).mp (c.right (h y) (h x) ((t.right _).mpr hy)
      ((t.right _).mpr hx) ((t.reverse _ _).mpr hxy))
  · intro x y w a b f g
    exact c.avoid (h w) (h y) (h x) ((t.reverse _ _).mpr b) ((t.reverse _ _).mpr a)
      ((t.upright _ _).mpr g) ((t.upright _ _).mpr f)

theorem exists_perm (c : Corner p q z) :
    ∃ e : α ≃ β, ∀ x, c.dot (t.col x).val (t.row (e x)).val := by
  have ex (x : α) : ∃ y, c.dot (t.col x).val (t.row y).val := by
    obtain ⟨j,hj⟩ := (c.cols _).mp (t.col x).isLt
    obtain ⟨y,hy⟩ := t.row.surjective ⟨j,(c.rows _).mpr ⟨_,hj⟩⟩
    exact ⟨y,by rw [hy]; exact hj⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro x y he
      have h := hf x
      rw [he] at h
      exact t.col.injective (Fin.ext (c.row_unique h (hf y)))
    · intro y
      obtain ⟨i,hi⟩ := (c.rows _).mp (t.row y).isLt
      obtain ⟨x,hx⟩ := t.col.surjective ⟨i,(c.cols _).mpr ⟨_,hi⟩⟩
      have h := hf x
      rw [hx] at h
      exact ⟨x,t.row.injective (Fin.ext (c.col_unique h hi))⟩
  exact ⟨Equiv.ofBijective f bij,hf⟩

noncomputable def equivalence : {e : α ≃ β // Good P Q e} ≃ Corner p q z := by
  apply Equiv.ofBijective t.encode
  constructor
  · intro e f he
    apply Subtype.ext
    apply Equiv.ext
    intro x
    have h : (t.encode e).dot (t.col x).val (t.row (e.val x)).val := ⟨x,rfl,rfl⟩
    rw [he] at h
    exact t.row.injective (Fin.ext ((t.encode f).col_unique h ⟨x,rfl,rfl⟩))
  · intro c
    obtain ⟨e,he⟩ := t.exists_perm c
    refine ⟨⟨e,t.good_of_dot c e he⟩,Corner.ext fun i j => ?_⟩
    constructor
    · rintro ⟨x,rfl,rfl⟩
      exact he x
    · intro h
      obtain ⟨x,hx⟩ := t.col.surjective ⟨i,(c.cols _).mpr ⟨_,h⟩⟩
      have h' := he x
      rw [hx] at h'
      exact ⟨x,congrArg Fin.val hx,c.col_unique h' h⟩

end Tracks
end IncCycles.Placement
