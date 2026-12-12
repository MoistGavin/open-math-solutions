/-
Site independence. Reorient the stack at any atom and identify all
positions described by the layer conditions in the three entries.
-/
import DiamondPeriodic
import Mathlib.Data.Int.ModEq

set_option autoImplicit false
namespace DiamondNet

/-- Reachability from a specified atom, with either orientation. -/
def walk (s : ℤ → Bool) (a : Atom) : ℕ → Atom → Prop
  | 0,v => v = a
  | n+1,v => ∃ w, walk s a n w ∧ Adj s w v

noncomputable def coordAt (s : ℤ → Bool) (a : Atom) (n : ℕ) : ℕ :=
  {v | walk s a n v ∧ ∀ j < n, ¬ walk s a j v}.ncard

def turn (t : Bool) (v : Atom) : Atom :=
  if t then ⟨-v.k,v.p,!v.top⟩ else v

def orient (s : ℤ → Bool) (t : Bool) (k : ℤ) :=
  if t then !(s (-k-1)) else s k

def based (s : ℤ → Bool) (a : Atom) : Stack :=
  ⟨orient s a.top,(turn a.top a).k,a.p⟩

theorem turn_twice (t : Bool) : Function.Involutive (turn t) := by
  rintro ⟨k,p,u⟩
  cases t <;> simp [turn]

theorem turn_adj (s : ℤ → Bool) (t : Bool) (v w : Atom) :
    Adj s v w ↔ Adj (orient s t) (turn t v) (turn t w) := by
  cases t with
  | false => rfl
  | true =>
    rcases v with ⟨k,p,t⟩
    rcases w with ⟨j,q,u⟩
    cases t <;> cases u <;> simp [Adj,orient,turn]
    · rw [show (-j = -k+1) ↔ k = j+1 by omega]
      apply or_congr Iff.rfl
      apply and_congr_right
      intro e
      rw [show k-1=j by omega,shift_reverse (s j)]
    · rw [show (-k = -j+1) ↔ j = k+1 by omega]
      apply or_congr Iff.rfl
      apply and_congr_right
      intro e
      rw [show j-1=k by omega,shift_reverse (s k)]

theorem walk_iff (s : ℤ → Bool) (a : Atom) (n : ℕ) (v : Atom) :
    walk s a n v ↔ Reach (based s a) n (turn a.top v) := by
  induction n generalizing v with
  | zero =>
    have h : site (based s a) 0 (based s a).origin false = turn a.top a := by
      rcases a with ⟨k,p,t⟩
      cases t <;> simp [site,based,turn]
    rw [walk,Reach,h,(turn_twice a.top).injective.eq_iff]
  | succ n ih =>
    constructor
    · rintro ⟨w,hw,e⟩
      exact ⟨_,(ih w).mp hw,(turn_adj s a.top w v).mp e⟩
    · rintro ⟨w,hw,e⟩
      obtain ⟨u,rfl⟩ := (turn_twice a.top).surjective w
      exact ⟨u,(ih u).mpr hw,(turn_adj s a.top u v).mpr e⟩

theorem based_coord (s : ℤ → Bool) (a : Atom) (n : ℕ) :
    coordAt s a n = coord (based s a) n := by
  unfold coordAt coord sphere
  apply Set.ncard_congr (fun v _ => turn a.top v)
  · intro v h
    simpa only [Set.mem_ofPred_eq,walk_iff] using h
  · exact fun _ _ _ _ e => (turn_twice a.top).injective e
  · intro v hv
    obtain ⟨w,rfl⟩ := (turn_twice a.top).surjective v
    exact ⟨w,by simpa only [Set.mem_ofPred_eq,walk_iff] using hv,rfl⟩

/-- The relative orientation of successive interlayer transitions as
seen from a lower or upper starting atom. -/
def profile (s : ℤ → Bool) (k : ℤ) (t : Bool) (i : ℤ) : Bool :=
  if t then !(s (k-1-i)) else s (k+i)

def relative (g : Stack) (i : ℤ) := g.sign (g.base+i)

theorem based_relative (s : ℤ → Bool) (a : Atom) :
    relative (based s a) = profile s a.k a.top := by
  funext i
  rcases a with ⟨k,p,t⟩
  cases t <;> simp [relative,based,orient,turn,profile,show -i+k-1=k-1-i by omega]

theorem cross_flip (s : ℕ → Bool) (m : ℕ) :
    cross (fun i => !(s i)) m = cross s m := by
  have hs : span (fun i => !(s i)) m = (span s m).swap := by
    induction m with
    | zero => rfl
    | succ m ih => cases e : s m <;> simp [span,e,ih,grow]
  simp [cross,hs,Nat.mul_comm]

theorem same_coord {g h : Stack}
    (he : ∀ i, (relative g i == relative g 0) = (relative h i == relative h 0)) (n : ℕ) :
    coord g n = coord h n := by
  have hs : (∀ i, relative g i = relative h i) ∨ (∀ i, relative g i = !(relative h i)) := by
    by_cases e : relative g 0 = relative h 0
    · have same : ∀ a b c d : Bool, (a == c) = (b == d) → c = d → a = b := by decide
      exact Or.inl fun i => same _ _ _ _ (he i) e
    · have diff : ∀ a b c d : Bool, (a == c) = (b == d) → c ≠ d → a = (!b) := by decide
      exact Or.inr fun i => diff _ _ _ _ (he i) e
  rw [coordination,coordination]
  cases hs with
  | inl h₀ =>
    have hu : g.up = h.up := funext fun i => h₀ i
    have hd : g.dn = h.dn := funext fun i => congrArg Bool.not (h₀ (-((i:ℤ)+1)))
    simp only [formula,hu,hd]
  | inr h₀ =>
    have hu : g.up = fun i => !(h.up i) := funext fun i => h₀ i
    have hd : g.dn = fun i => !(h.dn i) := funext fun i => congrArg Bool.not (h₀ (-((i:ℤ)+1)))
    simp only [formula,hu,hd,cross_flip]


/-- A hexagonal bilayer has the same letter on both sides. -/
def hexLayer (L : ℤ → ℤ) (k : ℤ) := L (k-1) == L (k+1)

/-- The other end of each oblique bond lies in a hexagonal layer,
while the starting layer is cubic. -/
def cubicByHex (L : ℤ → ℤ) (k : ℤ) (t : Bool) :=
  (!hexLayer L k) && hexLayer L (if t then k+1 else k-1)

def ResidueLabel (L : ℤ → ℤ) (p : ℕ) : Prop :=
  ∀ i j : ℤ, i ≡ j [ZMOD p] → L i = L j

theorem ResidueLabel.sign {L : ℤ → ℤ} {p : ℕ} (h : ResidueLabel L p)
    {k i j : ℤ} (e : i ≡ j [ZMOD p]) :
    (stacking L k).sign i = (stacking L k).sign j := by
  simp only [stacking,h _ _ (e.add_right 1),h i j e]

theorem ResidueLabel.hexLayer {L : ℤ → ℤ} {p : ℕ} (h : ResidueLabel L p)
    {i j : ℤ} (e : i ≡ j [ZMOD p]) :
    DiamondNet.hexLayer L i = DiamondNet.hexLayer L j := by
  simp only [DiamondNet.hexLayer,h _ _ (e.add_right 1),h _ _ (e.sub_right 1)]

theorem ResidueLabel.cubic {L : ℤ → ℤ} {p : ℕ} (h : ResidueLabel L p)
    {i j : ℤ} (e : i ≡ j [ZMOD p]) (t : Bool) :
    cubicByHex L i t = cubicByHex L j t := by
  unfold cubicByHex
  rw [h.hexLayer e]
  cases t
  · rw [if_neg (by decide),if_neg (by decide),h.hexLayer (e.sub_right 1)]
  · rw [if_pos rfl,if_pos rfl,h.hexLayer (e.add_right 1)]

theorem ResidueLabel.profile {L : ℤ → ℤ} {p : ℕ} (h : ResidueLabel L p)
    {k i j r u : ℤ} (e : i ≡ j [ZMOD p]) (d : r ≡ u [ZMOD p]) (t : Bool) :
    DiamondNet.profile (stacking L k).sign i t r =
    DiamondNet.profile (stacking L k).sign j t u := by
  simp only [DiamondNet.profile,h.sign (k:=k) (e.add d),
    h.sign (k:=k) ((e.sub_right 1).sub d)]

theorem residue {p : ℕ} (hp : 0 < p) (i : ℤ) :
    ∃ j : Fin p, i ≡ ↑j.val [ZMOD p] := by
  have e : 0 ≤ i % (p : ℤ) := Int.emod_nonneg _ (by omega)
  have l := Int.emod_lt_of_pos i (show 0 < (p : ℤ) by omega)
  exact ⟨⟨(i%p).toNat,by omega⟩,by
    change i ≡ ↑(i%p).toNat [ZMOD p]
    rw [Int.toNat_of_nonneg e]
    exact (Int.mod_modEq i p).symm⟩

theorem classify {L : ℤ → ℤ} {p : ℕ} (k : ℤ) (h : ResidueLabel L p) (hp : 0 < p)
    (c : ℤ → Bool → Bool)
    (hc : ∀ i j : ℤ, i ≡ j [ZMOD p] → ∀ t, c i t = c j t)
    (table : ∀ i : Fin p, ∀ t : Bool, c i.val t = true → ∀ j : Fin p,
      (profile (stacking L k).sign i.val t j.val == profile (stacking L k).sign i.val t 0) =
      (relative (stacking L k) j.val == relative (stacking L k) 0))
    (a : Atom) (ha : c a.k a.top = true) (n : ℕ) :
    coordAt (stacking L k).sign a n = coord (stacking L k) n := by
  rw [based_coord]
  apply same_coord
  intro x
  obtain ⟨i,e⟩ := residue hp a.k
  obtain ⟨j,d⟩ := residue hp x
  rw [hc _ _ e] at ha
  rw [based_relative,h.profile e d,h.profile e (Int.ModEq.refl 0),table i a.top ha j]
  unfold relative
  rw [h.sign (k:=k) (d.add_left _)]

theorem abac_labels : ResidueLabel abac 4 := by
  intro i j e
  change i%4 = j%4 at e
  simp only [abac,e]

theorem abcacb_labels : ResidueLabel abcacb 6 := by
  intro i j e
  change i%6 = j%6 at e
  simp only [abcacb,e]

theorem a403005_sites (a : Atom) (ha : hexLayer abac a.k) (n : ℕ) :
    coordAt net4.sign a n = coord net4 n :=
  classify 1 abac_labels (by decide) (fun k _ => hexLayer abac k)
    (fun _ _ e _ => abac_labels.hexLayer e) (by decide) a ha n

theorem a403066_sites (a : Atom) (ha : hexLayer abcacb a.k) (n : ℕ) :
    coordAt net6h.sign a n = coord net6h n :=
  classify 0 abcacb_labels (by decide) (fun k _ => hexLayer abcacb k)
    (fun _ _ e _ => abcacb_labels.hexLayer e) (by decide) a ha n

theorem a403291_sites (a : Atom) (ha : cubicByHex abcacb a.k a.top) (n : ℕ) :
    coordAt net6c.sign a n = coord net6c n :=
  classify 1 abcacb_labels (by decide) (cubicByHex abcacb)
    (fun _ _ e t => abcacb_labels.cubic e t) (by decide) a ha n

end DiamondNet
