import CycleStructure
import GridProof

/-!
Construction of the rank maps for actual increasing 3-cycles. The statements
work in arbitrary linearly ordered finite types, including Fin n.
-/
namespace IncCycles.Grid

variable {α : Type*} [LinearOrder α] {σ : Equiv.Perm α}

def rank : List α → α → ℕ
  | [], _ => 0
  | a::l, x => if x < a then 0 else if x = a then 1 else 2 + rank l x

theorem rank_mono (l : List α) : Monotone (rank l) := by
  intro x y h
  induction l with
  | nil => simp [rank]
  | cons a l ih =>
    by_cases hy : y < a
    · simp [rank,hy,lt_of_le_of_lt h hy]
    by_cases hx : x < a
    · simp [rank,hx]
    by_cases he : x = a
    · subst x
      simp only [rank,lt_irrefl,if_false,if_true,hy]
      split <;> omega
    have hne : y ≠ a := fun e => he (le_antisymm (e ▸ h) (le_of_not_gt hx))
    simp [rank,hy,hx,he,hne,ih]

private theorem unique_odd {l : List α} {i j : α}
    (e : rank l i = rank l j) (h : rank l i % 2 = 1) : i = j := by
  induction l with
  | nil => simp [rank] at h
  | cons a l ih =>
    simp only [rank] at h e
    by_cases hi : i < a
    · rw [if_pos hi] at h
      contradiction
    rw [if_neg hi] at h e
    by_cases hj : j < a
    · rw [if_pos hj] at e
      omega
    rw [if_neg hj] at e
    by_cases ei : i = a
    · rw [if_pos ei] at e
      split at e
      · exact ei.trans (by assumption : j = a).symm
      · omega
    rw [if_neg ei] at e h
    split at e
    · omega
    · exact ih (by omega) (by omega)

private theorem gap_of_not_mem {l : List α} {i : α} (hi : i ∉ l) :
    ∃ x : Fin (l.length+1), rank l i = 2*x.val := by
  induction l with
  | nil => exact ⟨0,rfl⟩
  | cons a l ih =>
    simp only [List.mem_cons,not_or] at hi
    by_cases h : i < a
    · exact ⟨0,by simp [rank,h]⟩
    obtain ⟨x,hx⟩ := ih hi.2
    refine ⟨x.succ,?_⟩
    simp only [rank, if_neg h, if_neg hi.1, Fin.val_succ]
    omega

private theorem make_frame {l : List α} {s : List Cell}
    (hoff : ∀ i, i ∉ l → σ (σ i) = i)
    (hclosed : ∀ i ∈ l, σ i ∈ l)
    (hodd : ∀ v ∈ s, v.1 % 2 = 1)
    (he : l.map (cell (rank l) σ) = s) :
    Frame (rank l) σ s l.length where
  mono := rank_mono l
  hit v hv := by
    rw [← he,List.mem_map] at hv
    obtain ⟨i,_,hi⟩ := hv
    exact ⟨i,hi⟩
  unique i j hi e := unique_odd (congrArg Prod.fst e) (hodd _ hi)
  off i h := by
    have hi : i ∉ l := fun k => h (he ▸ List.mem_map_of_mem k)
    have hin : σ i ∉ l := fun k => hi ((hoff i hi) ▸ hclosed (σ i) k)
    obtain ⟨x,hx⟩ := gap_of_not_mem hi
    obtain ⟨y,hy⟩ := gap_of_not_mem hin
    exact ⟨hoff i hi,x,y,Prod.ext hx hy⟩

theorem single_frame {a b c : α} (t : Triangle σ a b c)
    (h : ∀ i, i ∉ [a,b,c] → σ (σ i) = i) :
    Frame (rank [a,b,c]) σ one 3 := by
  apply make_frame h
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl <;> simp [t.first,t.second,t.last]
  · decide
  · have ab := t.ab
    have bc := t.bc
    have ac := lt_trans ab bc
    simp [one, cell, t.first,t.second,t.last,rank,ab.not_gt,bc.not_gt,ac.not_gt,
      ab.ne',bc.ne',ac.ne']

theorem double_frame {a b c d e f : α} (s : Triangle σ a b c) (t : Triangle σ d e f)
    (had : a < d) (heb : e < b) (hcf : c < f)
    (h : ∀ i, i ∉ [a,d,e,b,c,f] → σ (σ i) = i) :
    Frame (rank [a,d,e,b,c,f]) σ two 6 := by
  apply make_frame h
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [s.first,s.second,s.last,t.first,t.second,t.last]
  · decide
  · have de := t.ab
    have bc := s.bc
    have ae := lt_trans had de
    have ab := s.ab
    have ac := lt_trans ab bc
    have af := lt_trans ac hcf
    have db := lt_trans de heb
    have dc := lt_trans db bc
    have df := lt_trans dc hcf
    have ec := lt_trans heb bc
    have ef := t.bc
    have bf := lt_trans bc hcf
    simp [two,cell,s.first,s.second,s.last,t.first,t.second,t.last,rank,
      had.not_gt,ae.not_gt,ab.not_gt,ac.not_gt,af.not_gt,de.not_gt,db.not_gt,
      dc.not_gt,df.not_gt,heb.not_gt,ec.not_gt,ef.not_gt,bc.not_gt,bf.not_gt,hcf.not_gt,
      had.ne',ae.ne',ab.ne',ac.ne',af.ne',de.ne',db.ne',dc.ne',df.ne',heb.ne',ec.ne',
      ef.ne',bc.ne',bf.ne',hcf.ne']

variable [Fintype α]

theorem off_involutive (ha : Avoids σ) (hi : Increasing σ) (l : List α)
    (hl : ∀ x ∈ starts σ, x ∈ l ∧ σ x ∈ l ∧ σ (σ x) ∈ l)
    (i : α) (hnt : i ∉ l) : σ (σ i) = i := by
  rcases cycle_cases ha hi i with h|⟨a,b,c,t,h⟩
  · exact h
  have st : a ∈ starts σ := mem_starts.mpr (by rw [t.first,t.second]; exact t)
  obtain ⟨h₁,h₂,h₃⟩ := hl a st
  rw [t.first] at h₂ h₃
  rw [t.second] at h₃
  rcases h with rfl|rfl|rfl
  · exact False.elim (hnt h₁)
  · exact False.elim (hnt h₂)
  · exact False.elim (hnt h₃)

theorem single_tests (ha : Avoids σ) (hi : Increasing σ) {a b c : α}
    (t : Triangle σ a b c) (hs : starts σ = {a}) :
    Tests (rank [a,b,c]) σ one extraOne blockOne (0,6) ∧
    (Missing (rank [a,b,c]) σ (0,4) ∨ Missing (rank [a,b,c]) σ (2,6)) := by
  apply (one_iff (single_frame t (off_involutive ha hi _ ?_))).mp ha
  intro x hx
  rw [hs,Finset.mem_singleton] at hx
  subst x
  simp [t.first,t.second]

theorem double_tests (ha : Avoids σ) (hi : Increasing σ) {a b c d e f : α}
    (s : Triangle σ a b c) (t : Triangle σ d e f) (had : a < d)
    (hs : starts σ = {a,d}) :
    Tests (rank [a,d,e,b,c,f]) σ two extraTwo blockTwo (0,12) := by
  obtain ⟨_,_,heb,_,hcf⟩ := two_order ha s t had
  apply (two_iff (double_frame s t had heb hcf (off_involutive ha hi _ ?_))).mp ha
  intro x hx
  rw [hs,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl <;> simp [s.first,s.second,t.first,t.second]

end IncCycles.Grid
