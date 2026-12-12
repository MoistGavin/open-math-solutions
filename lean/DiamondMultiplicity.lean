/-
Exact number of oriented finite stacking windows with a fixed list of shell
counts. A window records the signs above and below the marked lower atom.
We count the sign words themselves, without taking a symmetry quotient.
-/
import DiamondInverse
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false
namespace DiamondNet

variable {s : ℕ → Bool} {m : ℕ}

instance (u : ℕ → Bool) (i : ℕ) : Decidable (balancedAt u i) :=
  Nat.decEq (span u i).1 (span u i).2

/-- Starting a new excursion gives a free sign, including at the empty cut. -/
abbrev FreeCut (u : ℕ → Bool) (n : ℕ) := {i : Fin n // balancedAt u i.val}

/-- Canonical representative of a finite word, padded by false after the end. -/
def Padded (u : ℕ → Bool) (n : ℕ) : Prop := ∀ i, n ≤ i → u i = false

abbrev HalfWords (u : ℕ → Bool) (n : ℕ) :=
  {v : ℕ → Bool // Excursions u v n ∧ Padded v n}

private def mark (c : FreeCut s m → Bool) : ℕ → Bool
  | 0 => if h : 0 < m then c ⟨⟨0,h⟩,rfl⟩ else false
  | i+1 => if h : i+1<m ∧ balancedAt s (i+1) then c ⟨⟨i+1,h.1⟩,h.2⟩ else mark c i

private theorem mark_at (c : FreeCut s m → Bool) (i : ℕ) (hi : i < m) (hb : balancedAt s i) :
    mark c i = c ⟨⟨i,hi⟩,hb⟩ := by
  cases i with
  | zero => rw [mark,dif_pos hi]
  | succ j => rw [mark,dif_pos ⟨hi,hb⟩]

private def unpack (c : FreeCut s m → Bool) : HalfWords s m := by
  let v := fun i => if i < m then (s i == mark c i) else false
  have eq (i : ℕ) (hi : i < m) : (s i == v i) = mark c i := by
    dsimp [v]
    rw [if_pos hi,Bool.beq_self_left]
  refine ⟨v,?_,fun i hi => if_neg (by omega)⟩
  intro i hi hb
  rw [eq i (by omega),eq (i+1) hi]
  symm
  rw [mark,dif_neg (fun e => hb e.2)]

private def pack (w : HalfWords s m) (i : FreeCut s m) := s i.val.val == w.val i.val.val

private theorem mark_pack (w : HalfWords s m) (i : ℕ) (hi : i < m) :
    mark (pack w) i = (s i == w.val i) := by
  induction i with
  | zero => exact mark_at (pack w) 0 hi rfl
  | succ j ih =>
    by_cases hb : balancedAt s (j+1)
    · exact mark_at (pack w) _ hi hb
    · rw [mark,dif_neg (fun e => hb e.2),ih (by omega)]
      exact w.property.1 j hi hb

/-- One bit at each balanced cut, with inverse given by carrying it forward. -/
def halfEquiv (u : ℕ → Bool) (n : ℕ) : HalfWords u n ≃ (FreeCut u n → Bool) where
  toFun := pack
  invFun := unpack
  left_inv w := by
    apply Subtype.ext
    funext i
    change (if i<n then (u i == mark (pack w) i) else false) = w.val i
    by_cases hi : i<n
    · rw [if_pos hi,mark_pack w i hi,Bool.beq_self_left]
    · rw [if_neg hi,w.property.2 i (by omega)]
  right_inv c := by
    funext i
    rcases i with ⟨⟨i,h⟩,b⟩
    change (u i == (if i<n then (u i == mark c i) else false)) = _
    rw [if_pos h,Bool.beq_self_left,mark_at c i h b]

theorem half_count (u : ℕ → Bool) (n : ℕ) :
    Nat.card (HalfWords u n) = 2 ^ Nat.card (FreeCut u n) := by
  rw [Nat.card_congr (halfEquiv u n),Nat.card_fun,
    Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool]

def joinSigns (u d : ℕ → Bool) : Stack :=
  ⟨fun k => match k with
    | .ofNat i => u i
    | .negSucc i => !(d i), 0, (0,0)⟩

@[simp] theorem join_up (u d : ℕ → Bool) : (joinSigns u d).up = u := by
  funext i
  simp [Stack.up,joinSigns]

@[simp] theorem join_dn (u d : ℕ → Bool) : (joinSigns u d).dn = d := by
  funext i
  unfold Stack.dn joinSigns
  rw [Int.zero_add]
  change (!(!d i)) = d i
  exact Bool.not_not _

/-- Two finite words accounting for all the shell counts through radius N.
The remaining signs are fixed to remove the multiplicity of extensions. -/
abbrev ProfileWords (g : Stack) (N : ℕ) :=
  {v : (ℕ → Bool) × (ℕ → Bool) //
    Observed g (joinSigns v.1 v.2) N ∧ Padded v.1 (N/2) ∧ Padded v.2 ((N+1)/2)}

def profileEquiv (g : Stack) (N : ℕ) :
    ProfileWords g N ≃ HalfWords g.up (N/2) × HalfWords g.dn ((N+1)/2) where
  toFun v := by
    have h := profile_iff.mp v.property.1
    rw [join_up,join_dn] at h
    exact (⟨v.val.1,h.1,v.property.2.1⟩,⟨v.val.2,h.2,v.property.2.2⟩)
  invFun v := by
    refine ⟨(v.1.val,v.2.val),?_,v.1.property.2,v.2.property.2⟩
    rw [profile_iff,join_up,join_dn]
    exact ⟨v.1.property.1,v.2.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact ambiguity. Each side contributes one binary decision at each
balanced prefix strictly shorter than the observed depth on that side. -/
theorem profile_count (g : Stack) (N : ℕ) :
    Nat.card (ProfileWords g N) =
      2 ^ (Nat.card (FreeCut g.up (N/2)) + Nat.card (FreeCut g.dn ((N+1)/2))) := by
  rw [Nat.card_congr (profileEquiv g N),Nat.card_prod,half_count,half_count,pow_add]

end DiamondNet
