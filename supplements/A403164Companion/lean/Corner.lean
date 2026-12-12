/-
A403164. A corner is a 123-avoiding permutation with two disjoint
distinguished decreasing pieces, the smallest p entries and the final q
positions. Positions x are counted from the RIGHT, values y from the bottom.
With these coordinates a forbidden chain runs downwards as x increases.
-/
import Mathlib.Logic.Equiv.Basic

namespace IncCycles

structure Corner (p q z : ℕ) where
  dot : ℕ → ℕ → Prop
  cols : ∀ x, x < p+q+z ↔ ∃ y, dot x y
  rows : ∀ y, y < p+q+z ↔ ∃ x, dot x y
  col_unique : ∀ {x y v}, dot x y → dot x v → y = v
  row_unique : ∀ {x y u}, dot x y → dot u y → x = u
  avoid : ∀ {x y u v a b}, dot x y → dot u v → dot a b →
    x < u → u < a → v < y → b < v → False
  disjoint : ∀ {x y}, dot x y → y < p → q ≤ x
  bottom : ∀ {x y u v}, dot x y → dot u v → y < p → v < p → y < v → x < u
  right : ∀ {x y u v}, dot x y → dot u v → x < q → u < q → x < u → y < v

namespace Corner
variable {p q z : ℕ}

@[ext] theorem ext {c d : Corner p q z} (h : ∀ x y, c.dot x y ↔ d.dot x y) : c = d := by
  cases c
  cases d
  congr
  exact funext fun x => funext fun y => propext (h x y)

def flip (c : Corner p q z) : Corner q p z where
  dot x y := c.dot y x
  cols x := by rw [Nat.add_comm q p]; exact c.rows x
  rows y := by rw [Nat.add_comm q p]; exact c.cols y
  col_unique := c.row_unique
  row_unique := c.col_unique
  avoid h k l a b d e := c.avoid l k h e d b a
  disjoint h hy := by
    apply Nat.le_of_not_lt
    intro hx
    exact (Nat.not_lt_of_ge (c.disjoint h hx)) hy
  bottom := c.right
  right := c.bottom

/-- Reflection across the anti-diagonal in the original convention. -/
def symmetry (p q z : ℕ) : Corner p q z ≃ Corner q p z :=
  ⟨flip, flip, fun _ => rfl, fun _ => rfl⟩

private def skip (q x : ℕ) := if x < q then x else x + 1

private theorem skip_lt {x u q : ℕ} : skip q x < skip q u ↔ x < u := by
  unfold skip
  split <;> split <;> omega

private theorem skip_ne (q x : ℕ) : skip q x ≠ q := by
  unfold skip
  split <;> omega

private theorem skip_eq {x u q : ℕ} (h : skip q x = skip q u) : x = u := by
  unfold skip at h
  split at h <;> split at h <;> omega

private theorem hit {q x : ℕ} (h : x ≠ q) : ∃ u, x = skip q u := by
  by_cases a : x < q
  · exact ⟨x, by simp [skip, a]⟩
  · refine ⟨x-1, ?_⟩
    unfold skip
    split <;> omega

/-- Delete the least entry just before the final q entries. -/
def erase (c : Corner (p+1) q z) (h : c.dot q 0) : Corner p q z where
  dot x y := c.dot (skip q x) (y+1)
  cols x := by
    have ht : x < p+q+z ↔ skip q x < p+1+q+z := by
      unfold skip
      split <;> omega
    rw [ht, c.cols]
    constructor
    · rintro ⟨y,hy⟩
      cases y with
      | zero => exact False.elim (skip_ne q x (c.row_unique hy h))
      | succ y => exact ⟨y, hy⟩
    · rintro ⟨y,hy⟩
      exact ⟨y+1,hy⟩
  rows y := by
    rw [show y < p+q+z ↔ y+1 < p+1+q+z by omega, c.rows]
    constructor
    · rintro ⟨x,hx⟩
      have hxq : x ≠ q := by
        rintro rfl
        exact Nat.succ_ne_zero y (c.col_unique hx h)
      obtain ⟨u,rfl⟩ := hit hxq
      exact ⟨u,hx⟩
    · rintro ⟨x,hx⟩
      exact ⟨skip q x,hx⟩
  col_unique h₁ h₂ := Nat.succ.inj (c.col_unique h₁ h₂)
  row_unique h₁ h₂ := skip_eq (c.row_unique h₁ h₂)
  avoid h₁ h₂ h₃ a b d e := c.avoid h₁ h₂ h₃ (skip_lt.mpr a) (skip_lt.mpr b)
    (Nat.succ_lt_succ d) (Nat.succ_lt_succ e)
  disjoint h₁ hy := by
    have := c.disjoint h₁ (Nat.succ_lt_succ hy)
    unfold skip at this
    split at this <;> omega
  bottom h₁ h₂ a b d := skip_lt.mp <| c.bottom h₁ h₂
    (Nat.succ_lt_succ a) (Nat.succ_lt_succ b) (Nat.succ_lt_succ d)
  right h₁ h₂ a b d := by
    simp only [skip, if_pos a, if_pos b] at h₁ h₂
    exact Nat.lt_of_succ_lt_succ (c.right h₁ h₂ a b d)

private def ins (c : Corner p q z) (x y : ℕ) :=
  (x = q ∧ y = 0) ∨ ∃ u v, c.dot u v ∧ x = skip q u ∧ y = v+1

/-- Insert 1 just before the distinguished suffix. -/
def insert (c : Corner p q z) : Corner (p+1) q z where
  dot := ins c
  cols x := by
    constructor
    · intro hx
      by_cases eq : x = q
      · exact ⟨0, .inl ⟨eq, rfl⟩⟩
      obtain ⟨u, rfl⟩ := hit eq
      have hu : u < p+q+z := by
        unfold skip at hx
        split at hx <;> omega
      obtain ⟨v,hv⟩ := (c.cols u).mp hu
      exact ⟨v+1, .inr ⟨u,v,hv,rfl,rfl⟩⟩
    · rintro ⟨y, (⟨rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩)⟩
      · omega
      · have := (c.cols u).mpr ⟨v,h⟩
        unfold skip
        split <;> omega
  rows y := by
    constructor
    · intro hy
      cases y with
      | zero => exact ⟨q, .inl ⟨rfl,rfl⟩⟩
      | succ v =>
        obtain ⟨u,h⟩ := (c.rows v).mp (by omega)
        exact ⟨skip q u, .inr ⟨u,v,h,rfl,rfl⟩⟩
    · rintro ⟨x, (⟨rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩)⟩
      · omega
      · have := (c.rows v).mpr ⟨u,h⟩
        omega
  col_unique := by
    rintro x y b (⟨rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩) (⟨eq,rfl⟩ | ⟨a,d,k,eq,rfl⟩)
    · rfl
    · exact False.elim (skip_ne _ a eq.symm)
    · exact False.elim (skip_ne q u eq)
    · obtain rfl := skip_eq eq
      rw [c.col_unique h k]
  row_unique := by
    rintro x y a (⟨rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩) (⟨rfl,eq⟩ | ⟨b,d,k,rfl,eq⟩)
    · rfl
    · omega
    · omega
    · obtain rfl := Nat.succ.inj eq
      rw [c.row_unique h k]
  avoid := by
    rintro x y u v a b h₁ h₂ h₃ hu ha hv hb
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨x,y,h₁,rfl,rfl⟩
    · omega
    rcases h₂ with ⟨rfl,rfl⟩ | ⟨u,v,h₂,rfl,rfl⟩
    · omega
    have hxu := skip_lt.mp hu
    rcases h₃ with ⟨rfl,rfl⟩ | ⟨a,b,h₃,rfl,rfl⟩
    · have huq : u < a := by
        unfold skip at ha
        split at ha <;> omega
      have := c.right h₁ h₂ (by omega) huq hxu
      omega
    · exact c.avoid h₁ h₂ h₃ hxu (skip_lt.mp ha) (by omega) (by omega)
  disjoint := by
    rintro x y (⟨rfl,rfl⟩ | ⟨u,v,h,rfl,rfl⟩) hy
    · omega
    · have := c.disjoint h (by omega)
      unfold skip
      split <;> omega
  bottom := by
    rintro x y u v h₁ h₂ hy hv hlt
    rcases h₂ with ⟨rfl,rfl⟩ | ⟨u,v,h₂,rfl,rfl⟩
    · omega
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨x,y,h₁,rfl,rfl⟩
    · have := c.disjoint h₂ (by omega)
      unfold skip
      split <;> omega
    · exact skip_lt.mpr (c.bottom h₁ h₂ (by omega) (by omega) (by omega))
  right := by
    rintro x y u v h₁ h₂ hx hu hlt
    rcases h₁ with ⟨rfl,rfl⟩ | ⟨x,y,h₁,rfl,rfl⟩
    · omega
    rcases h₂ with ⟨rfl,rfl⟩ | ⟨u,v,h₂,rfl,rfl⟩
    · omega
    apply Nat.succ_lt_succ
    apply c.right h₁ h₂ _ _ (skip_lt.mp hlt)
    · unfold skip at hx
      split at hx <;> omega
    · unfold skip at hu
      split at hu <;> omega

def eraseEquiv (p q z : ℕ) :
    {c : Corner (p+1) q z // c.dot q 0} ≃ Corner p q z where
  toFun c := erase c.val c.property
  invFun c := ⟨insert c, .inl ⟨rfl,rfl⟩⟩
  left_inv := by
    rintro ⟨c,h⟩
    apply Subtype.ext
    apply ext
    intro x y
    change ins (erase c h) x y ↔ c.dot x y
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨u,v,k,rfl,rfl⟩)
      · exact h
      · exact k
    · intro k
      cases y with
      | zero => exact .inl ⟨c.row_unique k h,rfl⟩
      | succ v =>
        have hx : x ≠ q := by
          rintro rfl
          exact Nat.succ_ne_zero v (c.col_unique k h)
        obtain ⟨u,rfl⟩ := hit hx
        exact .inr ⟨u,v,k,rfl,rfl⟩
  right_inv c := by
    apply ext
    intro x y
    change ins c (skip q x) (y+1) ↔ c.dot x y
    constructor
    · rintro (⟨_,h⟩ | ⟨u,v,k,e,f⟩)
      · omega
      · obtain rfl := skip_eq e
        obtain rfl := Nat.succ.inj f
        exact k
    · exact fun h => .inr ⟨x,y,h,rfl,rfl⟩

private theorem min_before {c : Corner (p+1) q z} (h : ¬ c.dot q 0) :
    ∃ x, q < x ∧ c.dot x 0 := by
  obtain ⟨x,hx⟩ := (c.rows 0).mp (by omega)
  have := c.disjoint hx (by omega)
  exact ⟨x,Nat.lt_of_le_of_ne this (by rintro rfl; exact h hx),hx⟩

private theorem promote_bound {c : Corner (p+1) q z} (h : ¬ c.dot q 0)
    {x y : ℕ} (k : c.dot x y) (hy : y < p+1) : q+1+y ≤ x := by
  induction y generalizing x with
  | zero =>
    obtain ⟨u,hu,hd⟩ := min_before h
    have := c.row_unique k hd
    omega
  | succ y ih =>
    obtain ⟨u,hu⟩ := (c.rows y).mp (by omega)
    have := c.bottom hu k (by omega) hy (by omega)
    have := ih hu (by omega)
    omega

theorem forced (c : Corner (p+1) q 0) : c.dot q 0 := by
  apply Classical.byContradiction
  intro h
  obtain ⟨u,hu⟩ := (c.rows p).mp (by omega)
  have := promote_bound h hu (by omega)
  have := (c.cols u).mpr ⟨_,hu⟩
  omega

def eraseBase (p q : ℕ) : Corner (p+1) q 0 ≃ Corner p q 0 :=
  (show Corner (p+1) q 0 ≃ {c : Corner (p+1) q 0 // c.dot q 0} from
    ⟨fun c => ⟨c, forced c⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩).trans
    (eraseEquiv p q 0)

/-- If the inspected value is not 1, adjoin it to the decreasing suffix. -/
def promote (c : Corner (p+1) q (z+1)) (h : ¬ c.dot q 0) :
    Corner (p+1) (q+1) z where
  dot := c.dot
  cols x := by rw [show p+1+(q+1)+z=p+1+q+(z+1) by omega]; exact c.cols x
  rows y := by rw [show p+1+(q+1)+z=p+1+q+(z+1) by omega]; exact c.rows y
  col_unique := c.col_unique
  row_unique := c.row_unique
  avoid := c.avoid
  bottom := c.bottom
  disjoint k hy := by
    have := promote_bound h k hy
    omega
  right := by
    intro x y u v k l hx hu hxu
    by_cases e : u < q
    · exact c.right k l (by omega) e hxu
    obtain rfl : q = u := by omega
    obtain ⟨a,ha,hd⟩ := min_before h
    have hv : 0 < v := Nat.pos_of_ne_zero (by rintro rfl; exact h l)
    rcases Nat.lt_trichotomy y v with hy | he | hy
    · exact hy
    · subst v
      have := c.row_unique k l
      omega
    · exact False.elim (c.avoid k l hd hxu ha hy hv)

def forget (c : Corner (p+1) (q+1) z) : Corner (p+1) q (z+1) where
  dot := c.dot
  cols x := by rw [show p+1+q+(z+1)=p+1+(q+1)+z by omega]; exact c.cols x
  rows y := by rw [show p+1+q+(z+1)=p+1+(q+1)+z by omega]; exact c.rows y
  col_unique := c.col_unique
  row_unique := c.row_unique
  avoid := c.avoid
  bottom := c.bottom
  disjoint k hy := Nat.le_of_succ_le (c.disjoint k hy)
  right k l hx hu hxu := c.right k l (by omega) (by omega) hxu

def promoteEquiv (p q z : ℕ) :
    {c : Corner (p+1) q (z+1) // ¬ c.dot q 0} ≃ Corner (p+1) (q+1) z where
  toFun c := promote c.val c.property
  invFun c := ⟨forget c, fun h => Nat.not_succ_le_self q (c.disjoint h (by omega))⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def splitEquiv (p q z : ℕ) :
    Corner (p+1) q (z+1) ≃ Corner p q (z+1) ⊕ Corner (p+1) (q+1) z := by
  classical
  exact (Equiv.sumCompl fun c : Corner (p+1) q (z+1) => c.dot q 0).symm.trans
    (Equiv.sumCongr (eraseEquiv p q (z+1)) (promoteEquiv p q z))

def markMin (z : ℕ) : Corner 0 0 (z+1) ≃ Corner 1 0 z where
  toFun c :=
    { dot := c.dot
      cols := by intro x; rw [show 1+0+z=0+0+(z+1) by omega]; exact c.cols x
      rows := by intro y; rw [show 1+0+z=0+0+(z+1) by omega]; exact c.rows y
      col_unique := c.col_unique
      row_unique := c.row_unique
      avoid := c.avoid
      bottom := by intros; omega
      right := c.right
      disjoint := by intros; omega }
  invFun c :=
    { dot := c.dot
      cols := by intro x; rw [show 0+0+(z+1)=1+0+z by omega]; exact c.cols x
      rows := by intro y; rw [show 0+0+(z+1)=1+0+z by omega]; exact c.rows y
      col_unique := c.col_unique
      row_unique := c.row_unique
      avoid := c.avoid
      bottom := by intros; omega
      right := c.right
      disjoint := by intros; omega }
  left_inv _ := rfl
  right_inv _ := rfl

def empty : Corner 0 0 0 where
  dot _ _ := False
  cols _ := by simp
  rows _ := by simp
  col_unique := by simp
  row_unique := by simp
  avoid := by simp
  bottom := by simp
  right := by simp
  disjoint := by simp

def emptyEquiv : Corner 0 0 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := empty
  left_inv c := by
    apply ext
    intro x y
    refine iff_of_false (fun h => h) (fun h => ?_)
    have := (c.cols x).mpr ⟨y,h⟩
    omega
  right_inv i := by omega
end Corner
end IncCycles
