/-
Longest run among a prefix of A403092. A spacing of d yields d-2 unit
gaps. The first two spacings in a generation dominate every later spacing.
-/
import HiccupLookup

set_option autoImplicit false
namespace Hiccup

variable {i k m n t x r j d u : ℕ}

theorem longest_mono : Monotone longest := by
  intro n n' hn
  obtain ⟨i,hi,hk,h⟩ := longest_spec n
  exact HasRun.le ⟨i,hi,by omega,h⟩

theorem Span.fragment (s : Span x d) (e : a t=x+1) (ht : 1≤t)
    (hn : t+u ≤ n+1) (hu : u+1<d) : u ≤ longest n := by
  apply HasRun.le
  refine ⟨t,ht,hn,?_⟩
  intro v hv
  rw [Nat.add_assoc,s.read e (by omega),s.read e (by omega)]
  omega

theorem Span.tight (s : Span x d) (hd : 1≤d) : Dense x (x+d) (d-1) := by
  intro i h h'
  by_cases hi : i=x
  · exact ⟨x,s.first,by omega,by omega⟩
  · exact ⟨x+d,s.last,h',by omega⟩

theorem Tail.tight (h : Tail x j) : Dense x (x+extent j) (j+7) := by
  induction j using Nat.twoStepInduction generalizing x with
  | zero => exact (h.1.dense (by decide)).concat (h.2.dense (by decide))
  | one =>
    exact (h.1.dense (by decide)).concat
      ((h.2.1.dense (by decide)).concat (h.2.2.dense (by decide)))
  | more j ih _ =>
    rw [extent,← Nat.add_assoc]
    exact (h.1.tight (by omega)).concat ((ih h.2).weaken (by omega))

theorem Dense.limits (h : Dense 1 x (m+1)) (hi : 1≤i) (hx : a i ≤ x)
    (unit : ∀ v<k, a (i+v+1)=a (i+v)+1) : k ≤ m := by
  have block (v : ℕ) (hv : v≤k) : a (i+v)=a i+v := by
    induction v with
    | zero => rfl
    | succ v ih =>
      rw [← Nat.add_assoc,unit v (by omega),ih (by omega),Nat.add_assoc]
  have := above hi
  obtain ⟨q,hq,lo,up⟩ := h (a i) (by omega) hx
  by_contra bad
  exact hq ⟨i+(q-a i),by omega,by rw [block _ (by omega)]; omega⟩

theorem Dense.before (h : Dense 1 x (m+1)) (hx : a (n+1) ≤ x+1) : longest n ≤ m := by
  obtain ⟨i,hi,hk,run⟩ := longest_spec n
  by_cases h0 : 0 < longest n
  · have := strict (show i < n+1 by omega)
    exact h.limits hi (by omega) run
  · omega

theorem Dense.after (h : Dense 1 x (m+1)) (e : a t=x+1) (hn : n+1=t+k) :
    longest n ≤ max m k := by
  obtain ⟨i,hi,hk,run⟩ := longest_spec n
  by_cases h0 : i<t
  · have := strict h0
    exact le_max_of_le_left (h.limits hi (by omega) run)
  · omega

def updated (m r j k : ℕ) :=
  max (max m (min k (r+3))) (min (k-(r+4)) (j+6))

theorem Round.complete (h : Round x r j) (covered : Dense 1 x (m+1)) :
    Dense 1 (nextZ x r j) (max (max m (r+3)) (j+6)+1) := by
  exact ((covered.weaken (by omega)).concat
    ((h.clock.tight (by omega)).weaken (by omega))).concat (h.tail.tight.weaken (by omega))

theorem Round.prefix (h : Round x r j) (hj : 2≤j) (covered : Dense 1 x (m+1))
    (e : a t=x+1) (ht : 1≤t) (best : m ≤ longest (t-1)) (hn : n+1=t+k)
    (endBound : a (n+1) ≤ nextZ x r j+1) :
    longest n = updated m r j k := by
  have old := le_trans best (longest_mono (show t-1 ≤ n by omega))
  have early : Dense 1 (x+(r+5)) (max m (r+3)+1) :=
    (covered.weaken (by omega)).concat ((h.clock.tight (by omega)).weaken (by omega))
  have first := h.clock.fragment (u:=min k (r+3)) (n:=n) e ht (by omega) (by omega)
  unfold updated
  by_cases hk : k<r+4
  · have bound := covered.after e hn
    omega
  · have step' : a (t+(r+4))=x+(r+5)+1 := h.clock.advance e ht (by omega)
    have bound := early.after step' (show n+1=t+(r+4)+(k-(r+4)) by omega)
    have cap' := (h.complete covered).before endBound
    have second := (h.tail.large hj).fragment (u:=min (k-(r+4)) (j+6)) (n:=n)
      step' (by omega) (by omega) (by omega)
    omega

end Hiccup
