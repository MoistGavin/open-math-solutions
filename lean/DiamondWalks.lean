/-
The two colours of the bipartite tetrahedral graph. A pair of steps
advances the budget on each plane. The odd shells reach one plane
further below the starting bilayer than above it.
-/
import DiamondSlices
import Mathlib.Data.Set.Card

set_option autoImplicit false
namespace DiamondNet

structure Atom where
  k : ℤ
  p : Point
  top : Bool
deriving DecidableEq

structure Stack where
  sign : ℤ → Bool
  base : ℤ
  origin : Point

/-- A bond is vertical within a bilayer or one of three prescribed
interlayer edges. A positive sign uses (1,1), (-2,1) and (1,-2). -/
def Adj (s : ℤ → Bool) (v w : Atom) : Prop :=
  w.top = !v.top ∧
   ((v.k = w.k ∧ v.p = w.p) ∨
    (if v.top then w.k = v.k+1 ∧ Shift (s v.k) v.p w.p
     else v.k = w.k+1 ∧ Shift (s w.k) w.p v.p))

theorem undirected {s : ℤ → Bool} {v w : Atom} (h : Adj s v w) : Adj s w v := by
  rcases v with ⟨k,p,t⟩
  rcases w with ⟨j,q,u⟩
  cases t <;> cases u <;> simp [Adj, eq_comm (a:=k) (b:=j), eq_comm (a:=p) (b:=q)] at * <;> assumption

def site (g : Stack) (k : ℤ) (p : Point) (t : Bool) : Atom := ⟨g.base+k,p,t⟩

def Reach (g : Stack) : ℕ → Atom → Prop
  | 0,v => v = site g 0 g.origin false
  | n+1,v => ∃ w, Reach g n w ∧ Adj g.sign w v

/-- Exactly the vertices at graph distance n from the specified lower atom. -/
def sphere (g : Stack) (n : ℕ) : Set Atom :=
  {v | Reach g n v ∧ ∀ j < n, ¬ Reach g j v}

noncomputable def coord (g : Stack) (n : ℕ) : ℕ := (sphere g n).ncard

variable (g : Stack)

theorem to_upper (n : ℕ) (k : ℤ) (v : Point) :
    Reach g (n+1) (site g k v true) ↔
      Reach g n (site g k v false) ∨
        ∃ u, Reach g n (site g (k+1) u false) ∧ Shift (!(g.sign (g.base+k))) u v := by
  constructor
  · rintro ⟨⟨j,u,t⟩,h,e⟩
    cases t with
    | true => simp [Adj,site] at e
    | false =>
      simp only [site,Adj,Bool.false_eq_true,if_false] at e
      rcases e.2 with ⟨rfl,rfl⟩|⟨hj,he⟩
      · exact Or.inl h
      · subst j
        exact Or.inr ⟨u,by simpa [site,add_assoc] using h,(shift_reverse _ _ _).mp he⟩
  · rintro (h|⟨u,h,e⟩)
    · exact ⟨_,h,by simp [Adj,site]⟩
    · exact ⟨_,h,by
        have he := (shift_reverse _ _ _).mpr e
        simp [site,Adj,add_assoc,he]⟩

theorem to_lower (n : ℕ) (k : ℤ) (v : Point) :
    Reach g (n+1) (site g (k+1) v false) ↔
      Reach g n (site g (k+1) v true) ∨
        ∃ u, Reach g n (site g k u true) ∧ Shift (g.sign (g.base+k)) u v := by
  constructor
  · rintro ⟨⟨j,u,t⟩,h,e⟩
    cases t with
    | false => simp [Adj,site] at e
    | true =>
      simp only [site,Adj,if_true] at e
      rcases e.2 with ⟨rfl,rfl⟩|⟨hj,he⟩
      · exact Or.inl h
      · have hh : j = g.base + k := by omega
        subst j
        exact Or.inr ⟨u,h,he⟩
  · rintro (h|⟨u,h,e⟩)
    · exact ⟨_,h,by simp [Adj,site]⟩
    · exact ⟨_,h,by simp [Adj,site,add_assoc,e]⟩

def Stack.up (i : ℕ) := g.sign (g.base+i)
def Stack.dn (i : ℕ) := !(g.sign (g.base + (-((i:ℤ)+1))))

def lower (m : ℕ) (k : ℤ) (v : Point) :=
  if 0 ≤ k then Band g.origin g.up m k.toNat v
  else Band g.origin g.dn m (-k).toNat v

def upper (m : ℕ) (k : ℤ) (v : Point) :=
  if 0 ≤ k then Band g.origin g.up m k.toNat v
  else Band g.origin g.dn (m+1) (-k).toNat v

theorem low_positive (m i : ℕ) (v : Point) :
    lower g m i v ↔ Band g.origin g.up m i v := by simp [lower]

theorem low_negative (m i : ℕ) (v : Point) :
    lower g m (-(i:ℤ)) v ↔ Band g.origin g.dn m i v := by
  by_cases h : i = 0
  · simp [h,lower,Band,span]
  · rw [lower,if_neg (by omega)]
    simp

theorem high_positive (m i : ℕ) (v : Point) :
    upper g m i v ↔ Band g.origin g.up m i v := by simp [upper]

theorem high_negative (m i : ℕ) (v : Point) :
    upper g m (-((i:ℤ)+1)) v ↔ Band g.origin g.dn (m+1) (i+1) v := by
  rw [upper,if_neg (by omega)]
  simp

theorem step_up (m : ℕ) (k : ℤ) (v : Point) :
    (lower g m k v ∨ ∃ u, lower g m (k+1) u ∧ Shift (!(g.sign (g.base+k))) u v) ↔
      upper g m k v := by
  cases k with
  | ofNat i =>
    change (lower g m i v ∨ ∃ u, lower g m (↑i+1) u ∧ Shift (!(g.up i)) u v) ↔ upper g m i v
    rw [show (i:ℤ)+1 = ↑(i+1) by omega]
    simp only [low_positive,high_positive,recede]
    tauto
  | negSucc i =>
    rw [show Int.negSucc i = -((i:ℤ)+1) by omega,show -((i:ℤ)+1)+1 = -↑i by omega]
    rw [show -((i:ℤ)+1) = -↑(i+1) by omega]
    simp only [low_negative]
    rw [show -(↑(i+1):ℤ) = -((i:ℤ)+1) by omega]
    change (_ ∨ ∃ u, Band g.origin g.dn m i u ∧ Shift (g.dn i) u v) ↔ _
    rw [advance,high_negative]
    exact or_iff_right_of_imp band_nested

theorem step_down (m : ℕ) (k : ℤ) (v : Point) :
    (upper g m (k+1) v ∨ ∃ u, upper g m k u ∧ Shift (g.sign (g.base+k)) u v) ↔
      lower g (m+1) (k+1) v := by
  cases k with
  | ofNat i =>
    change (upper g m (↑i+1) v ∨ ∃ u, upper g m i u ∧ Shift (g.up i) u v) ↔
      lower g (m+1) (↑i+1) v
    rw [show (i:ℤ)+1 = ↑(i+1) by omega]
    simp only [high_positive,advance,low_positive]
    exact or_iff_right_of_imp band_nested
  | negSucc i =>
    rw [show Int.negSucc i = -((i:ℤ)+1) by omega,show -((i:ℤ)+1)+1 = -↑i by omega]
    rw [show g.sign (g.base + (-(↑i+1))) = !(g.dn i) by simp [Stack.dn]]
    simp only [high_negative,recede,low_negative]
    cases i with
    | zero =>
      simp [upper,Band,span]
      exact disk_nested _ _ _ _
    | succ i =>
      rw [show -(↑(i+1):ℤ) = -((i:ℤ)+1) by omega,high_negative]
      tauto

theorem even_reach (m : ℕ) (k : ℤ) (v : Point) :
    Reach g (2*m) (site g k v false) ↔ lower g m k v := by
  induction m generalizing k v with
  | zero =>
    by_cases h : k = 0
    · simp [h,Reach,site,lower,Band,span,pad,disk_start,eq_comm]
    · simp [Reach,site,lower,Band]
      split <;> omega
  | succ m ih =>
    have odd (l : ℤ) (x : Point) : Reach g (2*m+1) (site g l x true) ↔ upper g m l x := by
      simp only [to_upper,ih,step_up]
    obtain ⟨j,rfl⟩ : ∃ j : ℤ, k = j+1 := ⟨k-1,by omega⟩
    rw [show 2*(m+1) = 2*m+1+1 by omega,to_lower]
    simp only [odd,step_down]

theorem odd_reach (m : ℕ) (k : ℤ) (v : Point) :
    Reach g (2*m+1) (site g k v true) ↔ upper g m k v := by
  simp only [to_upper,even_reach,step_up]

theorem colour {n : ℕ} {v : Atom} (h : Reach g n v) :
    (v.top = true ↔ n % 2 = 1) := by
  induction n generalizing v with
  | zero =>
    change v = _ at h
    simp [h,site]
  | succ n ih =>
    obtain ⟨w,hw,e⟩ := h
    have := ih hw
    rw [e.1]
    cases a : w.top <;> simp [a] at this ⊢ <;> omega

theorem two_more {n : ℕ} {v : Atom} (h : Reach g n v) : Reach g (n+2) v := by
  let u := {v with top := !v.top}
  have e : Adj g.sign v u := by simp [Adj,u]
  exact ⟨u,⟨v,h,e⟩,undirected e⟩

theorem even_more {n : ℕ} {v : Atom} (h : Reach g n v) (i : ℕ) :
    Reach g (n+2*i) v := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [show n+2*(i+1) = n+2*i+2 by omega]
    exact two_more g ih

theorem sphere_eq (n : ℕ) :
    sphere g (n+2) = {v | Reach g (n+2) v} \ {v | Reach g n v} := by
  ext v
  change (_ ∧ ∀ j < n+2, ¬ Reach g j v) ↔ Reach g (n+2) v ∧ ¬Reach g n v
  constructor
  · exact fun h => ⟨h.1,h.2 n (by omega)⟩
  · rintro ⟨h,hn⟩
    refine ⟨h,?_⟩
    intro j hj e
    have := (colour g h).symm.trans (colour g e)
    obtain ⟨i,hi⟩ : ∃ i : ℕ, n = j+2*i := ⟨(n-j)/2,by omega⟩
    exact hn (hi.symm ▸ even_more g e i)

theorem first_sphere (n : ℕ) (hn : n ≤ 1) :
    sphere g n = {v | Reach g n v} := by
  ext v
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h,?_⟩
    intro j hj e
    have := (colour g h).symm.trans (colour g e)
    omega

end DiamondNet
