/-
Random access to a descending tail of hole spacings. Skipping m spacings
discards exactly m*(j+8-m) present integers. The final short spacings have
a separate constant-size correction.
-/
import HiccupSelect
import HiccupEstimates

set_option autoImplicit false
namespace Hiccup

variable {t x d j m u : ℕ}

theorem Span.read (s : Span x d) (e : a t=x+1) (hu : u+1<d) :
    a (t+u) = x+1+u := by
  induction u with
  | zero => exact e
  | succ u ih =>
    have prev := ih (by omega)
    rw [← Nat.add_assoc,hit_successor (s.inside _ (by omega) (by omega)),prev]
    omega

theorem Span.advance (s : Span x d) (e : a t=x+1) (ht : 1≤t) (hd : 2≤d) :
    a (t+(d-1)) = x+d+1 := by
  have prev := s.read (u:=d-2) e (by omega)
  rw [show t+(d-2)=t+(d-1)-1 by omega] at prev
  rcases step (show 2 ≤ t+(d-1) by omega) with ⟨h,_⟩|⟨h,_⟩
  · exact (s.last ⟨t+(d-1),by omega,by omega⟩).elim
  · omega

theorem Span.ends (s : Span x d) (e : a t=x+1) (ht : 1≤t) (hd : 2≤d)
    (hu : a (t+u) ≤ x+d) : u+1 < d := by
  have h := s.advance e ht hd
  have := strict.lt_iff_lt.mp (show a (t+u) < a (t+(d-1)) by omega)
  omega

def presentCount (j m : ℕ) := m*(j+8-m)

theorem presentCount_step (hm : m+1 ≤ j/2) :
    presentCount j (m+1) = presentCount j m + (j-2*m+7) := by
  obtain ⟨k,hk⟩ : ∃ k, j = 2*m+k+2 := ⟨j-2*m-2,by omega⟩
  subst j
  unfold presentCount
  rw [show 2*m+k+2+8-(m+1)=m+k+9 by omega,
    show 2*m+k+2+8-m=m+k+10 by omega,show 2*m+k+2-2*m=k+2 by omega]
  ring

theorem Tail.advanceMany (h : Tail x j) (e : a t=x+1) (ht : 1≤t) (hm : m≤j/2) :
    let c := presentCount j m
    let v := x+c+m
    let l := j-2*m
    Tail v l ∧ a (t+c)=v+1 ∧ v+extent l=x+extent j := by
  induction m with
  | zero =>
    simp only [presentCount,Nat.zero_mul,Nat.mul_zero,Nat.add_zero,Nat.sub_zero]
    exact ⟨h,e,trivial⟩
  | succ m ih =>
    obtain ⟨tail,start,finish⟩ := ih (by omega)
    obtain ⟨k,hk⟩ : ∃ k, j-2*m=k+2 := ⟨j-2*m-2,by omega⟩
    rw [hk,Tail] at tail
    rw [hk,extent] at finish
    have s := tail.1.advance start (by omega) (by omega)
    dsimp only
    rw [presentCount_step hm,show j-2*(m+1)=k by omega]
    refine ⟨?_,?_,by omega⟩
    · rw [show x+(presentCount j m+(j-2*m+7))+(m+1) =
        x+presentCount j m+m+(k+10) by omega]
      exact tail.2
    · rw [show t+(presentCount j m+(j-2*m+7)) =
        t+presentCount j m+(k+10-1) by omega]
      omega

def correction : ℕ → ℕ → ℕ
  | 0,u => if u<3 then 0 else 1
  | 1,u => if u<4 then 0 else if u<7 then 1 else 2
  | _+2,_ => 0

theorem Tail.readZero (h : Tail x 0) (e : a t=x+1) (ht : 1≤t)
    (hu : a (t+u) ≤ x+7) : a (t+u) = x+1+u+correction 0 u := by
  rw [correction]
  split
  · exact h.1.read e (by omega)
  · have e' : a (t+3) = x+4+1 := h.1.advance e ht (by decide)
    rw [show t+u=t+3+(u-3) by omega] at hu ⊢
    have h' := h.2.ends (u:=u-3) e' (by omega) (by decide) hu
    rw [h.2.read e' h']
    omega

theorem Tail.readRemaining (h : Tail x j) (e : a t=x+1) (ht : 1≤t)
    (hu : a (t+u) ≤ x+extent j) (hcut : 2≤j → u<j+7) :
    a (t+u) = x+1+u+correction j u := by
  match j with
  | 0 => exact h.readZero e ht hu
  | 1 =>
    rw [correction]
    split
    · exact h.1.read e (by omega)
    · have e' : a (t+4) = x+5+1 := h.1.advance e ht (by decide)
      rw [show t+u=t+4+(u-4) by omega] at hu ⊢
      have h' : Tail (x+5) 0 := h.2
      rw [h'.readZero e' (by omega) hu,correction]
      split_ifs <;> omega
  | k+2 =>
    rw [correction]
    have := hcut (by omega)
    exact h.1.read e (by omega)

def skipCount (j u : ℕ) :=
  cut (fun m => m ≤ j/2 ∧ presentCount j m ≤ u) 0 (j/2+1)

def tailAt (x j u : ℕ) :=
  let m := skipCount j u
  x+1+u+m+correction (j-2*m) (u-presentCount j m)

theorem Tail.read (h : Tail x j) (e : a t=x+1) (ht : 1≤t)
    (hu : a (t+u) ≤ x+extent j) : a (t+u) = tailAt x j u := by
  let m := skipCount j u
  obtain ⟨_,_,⟨hm,hc⟩,hf⟩ := cut_spec (fun b => b ≤ j/2 ∧ presentCount j b ≤ u)
    0 (j/2+1) (by omega) (by simp [presentCount]) (by omega)
  change m ≤ j/2 at hm
  change presentCount j m ≤ u at hc
  change ¬(m+1 ≤ j/2 ∧ presentCount j (m+1) ≤ u) at hf
  obtain ⟨tail,start,finish⟩ := h.advanceMany e ht hm
  have stop : 2 ≤ j-2*m → u-presentCount j m < j-2*m+7 := by
    intro h2
    have h' : m+1 ≤ j/2 := by omega
    have := presentCount_step h'
    omega
  rw [show t+u=t+presentCount j m+(u-presentCount j m) by omega] at hu ⊢
  rw [← finish] at hu
  rw [tail.readRemaining start (by omega) hu stop]
  change _ = x+1+u+m+correction (j-2*m) (u-presentCount j m)
  omega

end Hiccup
