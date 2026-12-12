import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic
import Avoidance
import GridCertificate

/-!
From the finite rank calculations to actual permutations. A frame identifies
the prescribed labels, with involutive points in gaps. It does not impose any
avoidance hypothesis. The two final iff results separate the unrestricted
corner from the decreasing cells outside it.
-/
namespace IncCycles.Grid

variable {α : Type*} [LinearOrder α]

def cell (r : α → ℕ) (σ : Equiv.Perm α) (i : α) : Cell := (r i,r (σ i))

structure Frame (r : α → ℕ) (σ : Equiv.Perm α) (s : List Cell) (m : ℕ) : Prop where
  mono : Monotone r
  hit : ∀ v ∈ s, ∃ i, cell r σ i = v
  unique : ∀ i j, cell r σ i ∈ s → cell r σ i = cell r σ j → i = j
  off : ∀ i, cell r σ i ∉ s → σ (σ i) = i ∧ ∃ x y : Fin (m+1), cell r σ i = gap x y

def On (r : α → ℕ) (σ : Equiv.Perm α) (cs : List Cell) : Prop :=
  ∀ i j k, cell r σ i ∈ cs → cell r σ j ∈ cs → cell r σ k ∈ cs →
    i < j → j < k → σ i < σ j → σ j < σ k → False

/-- The two corners and all cells of the grid away from them. -/
structure Tests (r : α → ℕ) (σ : Equiv.Perm α) (s ex block : List Cell) (z : Cell) : Prop where
  allowed : ∀ i, cell r σ i ∈ s ++ ex
  down : ∀ i j, i < j → σ i < σ j → cell r σ i = cell r σ j →
    cell r σ i = z ∨ cell r σ i = z.swap
  corner : On r σ block
  transpose : On r σ (block.map Prod.swap)

variable {r : α → ℕ} {σ : Equiv.Perm α} {s ex block : List Cell} {m : ℕ} {z : Cell}

private theorem real_lt (f : Frame r σ s m) {i j : α}
    (h : lt (cell r σ i) (cell r σ j)) : i < j ∧ σ i < σ j :=
  ⟨lt_of_not_ge fun e => (not_le_of_gt h.1) (f.mono e),
   lt_of_not_ge fun e => (not_le_of_gt h.2) (f.mono e)⟩

private theorem safety (f : Frame r σ s m) (ha : Avoids σ) (i : α) :
    safe s (cell r σ i) := by
  intro a ha' b hb'
  obtain ⟨u,rfl⟩ := f.hit a ha'
  obtain ⟨v,rfl⟩ := f.hit b hb'
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h,k⟩
    exact ha u v i (real_lt f h).1 (real_lt f k).1 (real_lt f h).2 (real_lt f k).2
  · rintro ⟨h,k⟩
    exact ha u i v (real_lt f h).1 (real_lt f k).1 (real_lt f h).2 (real_lt f k).2
  · rintro ⟨h,k⟩
    exact ha i u v (real_lt f h).1 (real_lt f k).1 (real_lt f h).2 (real_lt f k).2

private theorem necessary (f : Frame r σ s m)
    (tab : ∀ x y : Fin (m+1), safe s (gap x y) ∧ safe s (gap y x) ↔ gap x y ∈ ex)
    (hw : ∀ c ∈ ex, c = z ∨ c = z.swap ∨ witnessed s c)
    (ha : Avoids σ) : Tests r σ s ex block z := by
  have other (i : α) (h : cell r σ i ∉ s) : cell r σ i ∈ ex := by
    obtain ⟨he,x,y,hxy⟩ := f.off i h
    have hs := safety f ha i
    have ht := safety f ha (σ i)
    have ht' : cell r σ (σ i) = gap y x := by
      rw [show cell r σ (σ i) = (cell r σ i).swap by simp [cell,he],hxy]
      rfl
    rw [hxy] at hs ⊢
    rw [ht'] at ht
    exact (tab x y).mp ⟨hs,ht⟩
  refine ⟨fun i => List.mem_append.mpr (Classical.or_iff_not_imp_left.mpr (other i)), ?_,
    fun i j k _ _ _ => ha i j k, fun i j k _ _ _ => ha i j k⟩
  intro i j hij hv he
  have hns : cell r σ i ∉ s := fun h => hij.ne (f.unique i j h he)
  rcases hw _ (other i hns) with h | h | ⟨a,ha',h⟩
  · exact .inl h
  · exact .inr h
  · obtain ⟨u,rfl⟩ := f.hit a ha'
    rcases h with h | h
    · exact False.elim (ha u i j (real_lt f h).1 hij (real_lt f h).2 hv)
    · rw [he] at h
      exact False.elim (ha i j u hij (real_lt f h).1 hv (real_lt f h).2)

private theorem sufficient (f : Frame r σ s m) (t : Tests r σ s ex block z)
    (hz : separated (s ++ ex) z block)
    (ht : separated (s ++ ex) z.swap (block.map Prod.swap))
    {lo hi : List Cell} (hl : decreasing lo) (hh : decreasing hi)
    (cover : ∀ i, cell r σ i = z ∨ cell r σ i = z.swap ∨
      cell r σ i ∈ lo ∨ cell r σ i ∈ hi) : Avoids σ := by
  intro i j k hij hjk hy hv
  have hik := lt_trans hij hjk
  have hw := lt_trans hy hv
  have weak {a b : α} (h : a < b) (g : σ a < σ b) :
      le (cell r σ a) (cell r σ b) := ⟨f.mono h.le, f.mono g.le⟩
  have off {c : Cell} {b : List Cell} (hc : separated (s ++ ex) c b) (hb : On r σ b)
      (he : cell r σ i = c ∨ cell r σ j = c ∨ cell r σ k = c) : False := by
    have refl (a : α) : le (cell r σ a) (cell r σ a) := ⟨le_rfl,le_rfl⟩
    have mem (a : α) (h : le (cell r σ a) c ∨ le c (cell r σ a)) :=
      hc _ (t.allowed a) h
    rcases he with rfl | rfl | rfl
    · exact hb i j k (mem i (.inl (refl i))) (mem j (.inr (weak hij hy)))
        (mem k (.inr (weak hik hw))) hij hjk hy hv
    · exact hb i j k (mem i (.inl (weak hij hy))) (mem j (.inl (refl j)))
        (mem k (.inr (weak hjk hv))) hij hjk hy hv
    · exact hb i j k (mem i (.inl (weak hik hw))) (mem j (.inl (weak hjk hv)))
        (mem k (.inl (refl k))) hij hjk hy hv
  have noc := off hz t.corner
  have notr := off ht t.transpose
  have lies (a : α) (hm : a = i ∨ a = j ∨ a = k) : cell r σ a ∈ lo ∨ cell r σ a ∈ hi := by
    rcases cover a with h | h | h
    · exact False.elim (noc (by rcases hm with rfl|rfl|rfl <;> simp [h]))
    · exact False.elim (notr (by rcases hm with rfl|rfl|rfl <;> simp [h]))
    · exact h
  have diff {a b : α} (hm : a = i ∨ a = j) (h : a < b) (g : σ a < σ b)
      {l : List Cell} (hd : decreasing l) (ha : cell r σ a ∈ l) (hb : cell r σ b ∈ l) :
      False := by
    rcases t.down a b h g (hd _ ha _ hb (weak h g)) with eq | eq
    · exact noc (by rcases hm with rfl|rfl <;> simp [eq])
    · exact notr (by rcases hm with rfl|rfl <;> simp [eq])
  rcases lies i (.inl rfl) with a|a <;> rcases lies j (.inr (.inl rfl)) with b|b
  · exact diff (.inl rfl) hij hy hl a b
  · rcases lies k (.inr (.inr rfl)) with c|c
    · exact diff (.inl rfl) hik hw hl a c
    · exact diff (.inr rfl) hjk hv hh b c
  · rcases lies k (.inr (.inr rfl)) with c|c
    · exact diff (.inr rfl) hjk hv hl b c
    · exact diff (.inl rfl) hik hw hh a c
  · exact diff (.inl rfl) hij hy hh a b

theorem two_iff (f : Frame r σ two 6) :
    Avoids σ ↔ Tests r σ two extraTwo blockTwo (0,12) := by
  refine ⟨necessary f two_table verify_two.1, fun t => ?_⟩
  exact sufficient f t verify_two.2.1 verify_two.2.2.1 verify_two.2.2.2.1
    verify_two.2.2.2.2 fun i => cover_two _ (t.allowed i)

def Missing (r : α → ℕ) (σ : Equiv.Perm α) (a : Cell) : Prop :=
  ∀ i, cell r σ i ≠ a ∧ cell r σ i ≠ a.swap

theorem exclusion (f : Frame r σ one 3) (ha : Avoids σ) :
    Missing r σ (0,4) ∨ Missing r σ (2,6) := by
  have transpose {c : Cell} (h : c ∉ one) (i : α) (e : cell r σ i = c) :
      cell r σ (σ i) = c.swap := by
    have hi := (f.off i (by rw [e]; exact h)).1
    rw [← e]
    simp [cell,hi]
  have no (i j : α) (h : cell r σ i = (4,0)) (k : cell r σ j = (6,2)) : False := by
    obtain ⟨u,hu⟩ := f.hit (5,1) (by decide)
    have h₁ := real_lt f (i := i) (j := u) (by rw [h,hu]; decide)
    have h₂ := real_lt f (i := u) (j := j) (by rw [hu,k]; decide)
    exact ha i u j h₁.1 h₂.1 h₁.2 h₂.2
  by_cases hx : ∃ i, cell r σ i = (4,0)
  · obtain ⟨i,hi⟩ := hx
    exact .inr fun j => ⟨fun e => no i (σ j) hi (transpose (by decide) j e), no i j hi⟩
  · exact .inl fun i => ⟨fun e => hx ⟨σ i, transpose (by decide) i e⟩,fun e => hx ⟨i,e⟩⟩

theorem one_iff (f : Frame r σ one 3) :
    Avoids σ ↔ Tests r σ one extraOne blockOne (0,6) ∧
      (Missing r σ (0,4) ∨ Missing r σ (2,6)) := by
  refine ⟨fun h => ⟨necessary f one_table verify_one.1 h, exclusion f h⟩, ?_⟩
  rintro ⟨t,h⟩
  rcases h with h|h
  · exact sufficient f t verify_one.2.1 verify_one.2.2.1 cover_no_x.1 verify_one.2.2.2.2
      fun i => cover_no_x.2 _ (t.allowed i) (h i).1 (h i).2
  · exact sufficient f t verify_one.2.1 verify_one.2.2.1 verify_one.2.2.2.1 cover_no_y.1
      fun i => cover_no_y.2 _ (t.allowed i) (h i).1 (h i).2

end IncCycles.Grid
