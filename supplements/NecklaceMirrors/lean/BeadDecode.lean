import BeadBits

/-! A cut just before a one-run gives a normalized word. Normalized words
have unique positive alternating block lists, including on short circles. -/

namespace Bead

def Normal (w : Word) : Prop := w.head? = some true ∧ w.getLast? = some false

theorem normal_bits {l : List Block} (h : l ≠ []) : Normal (bits l) :=
  ⟨bits_first h, bits_last h⟩

theorem Normal.nonempty {w : Word} (h : Normal w) : w ≠ [] := by
  intro hw
  rw [hw] at h
  have hf := h.1
  contradiction

private theorem first_color (c : Bool) (w : Word) :
    ∃ n u, w = List.replicate n c ++ u ∧ (u = [] ∨ u.head? = some (!c)) := by
  induction w with
  | nil => exact ⟨0, [], rfl, .inl rfl⟩
  | cons x w ih =>
    by_cases he : x = c
    · obtain ⟨n,u,h,h'⟩ := ih
      exact ⟨n+1, u, by rw [List.replicate_succ, List.cons_append, ← h, he], h'⟩
    · have hx : x = !c := by cases x <;> cases c <;> simp_all
      exact ⟨0, x::w, rfl, .inr (by rw [List.head?_cons, hx])⟩

private theorem long_prefix {c : Bool} {w : Word} (h : w.head? = some c) :
    ∃ n u, 0 < n ∧ w = List.replicate n c ++ u ∧ (u = [] ∨ u.head? = some (!c)) := by
  obtain ⟨n,u,he,hu⟩ := first_color c w
  refine ⟨n,u,?_,he,hu⟩
  by_contra hn
  have hn' : n = 0 := by omega
  rw [hn', List.replicate_zero, List.nil_append] at he
  subst w
  rcases hu with h' | h'
  · simp [h'] at h
  · rw [h'] at h
    cases c <;> contradiction

theorem decode {w : Word} (hw : Normal w) : ∃ l, bits l = w := by
  have hs := hw.2
  obtain ⟨a,u,ha,he,hu⟩ := long_prefix hw.1
  have hne : u ≠ [] := by
    intro h
    rw [he, h, List.append_nil, List.getLast?_replicate, if_neg ha.ne'] at hs
    contradiction
  have hf : u.head? = some false := hu.resolve_left hne
  obtain ⟨b,v,hb,hf',hv⟩ := long_prefix hf
  have hlen : v.length < w.length := by
    rw [he, hf', List.length_append, List.length_append, List.length_replicate,
      List.length_replicate]
    omega
  have rest : ∃ l, bits l = v := by
    by_cases h : v = []
    · exact ⟨[],h.symm⟩
    · rw [he, List.getLast?_append_of_ne_nil _ hne, hf',
        List.getLast?_append_of_ne_nil _ h] at hs
      exact decode (w := v) ⟨hv.resolve_left h,hs⟩
  obtain ⟨l,rfl⟩ := rest
  exact ⟨⟨a,b,ha,hb⟩ :: l, by rw [bits_cons, he, hf']⟩
termination_by w.length

theorem normalize {w : Word} (h1 : true ∈ w) (h0 : false ∈ w) :
    ∃ u, w ~r u ∧ Normal u := by
  obtain ⟨x,y,he⟩ := List.mem_iff_append.mp h0
  have hr : w ~r (false :: y ++ x) := by rw [he]; exact List.isRotated_append
  obtain ⟨n,u,hn,hu,hh⟩ := long_prefix (w := false :: y ++ x) (c := false) rfl
  have hmem := hr.mem_iff.mp h1
  have hne : u ≠ [] := by
    intro h
    simp [hu,h] at hmem
  rw [hu] at hr
  refine ⟨u ++ List.replicate n false, hr.trans List.isRotated_append, ?_, ?_⟩
  · rw [List.head?_append_of_ne_nil _ hne]
    exact hh.resolve_left hne
  · simp [List.getLast?_append, List.getLast?_replicate, hn.ne']

private theorem read_prefix {c : Bool} {u : Word} (h : u = [] ∨ u.head? = some (!c))
    (n : ℕ) :
    (List.replicate n c ++ u).takeWhile (fun b => b == c) = List.replicate n c := by
  rw [List.takeWhile_append, List.takeWhile_replicate, if_pos (by simp)]
  rcases h with h | h
  · simp [h]
  · obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp h
    rw [List.takeWhile_cons_of_neg, List.append_nil]
    cases c <;> simp

private theorem unique_prefix {c : Bool} {u v : Word} {n m : ℕ}
    (hu : u = [] ∨ u.head? = some (!c)) (hv : v = [] ∨ v.head? = some (!c))
    (he : List.replicate n c ++ u = List.replicate m c ++ v) :
    n = m ∧ u = v := by
  have hp := congrArg (List.takeWhile (fun b => b == c)) he
  rw [read_prefix hu, read_prefix hv] at hp
  have hn := congrArg List.length hp
  rw [List.length_replicate, List.length_replicate] at hn
  exact ⟨hn,List.append_inj_right he (by rw [hn])⟩

private theorem false_prefix (p : Block) (l : List Block) :
    (List.replicate p.zeros false ++ bits l).head? = some false := by
  simp [List.head?_append, List.head?_replicate, p.pos₀.ne']

private theorem bits_initial (l : List Block) :
    bits l = [] ∨ (bits l).head? = some true := by
  by_cases h : l = []
  · exact .inl (bits_eq_nil.mpr h)
  · exact .inr (bits_first h)

theorem bits_injective : Function.Injective bits := by
  intro l m h
  induction l generalizing m with
  | nil => exact (bits_eq_nil.mp h.symm).symm
  | cons p l ih =>
    cases m with
    | nil => exact (bits_eq_nil.mp h)
    | cons q m =>
      rw [bits_cons, bits_cons] at h
      obtain ⟨h1,h2⟩ := unique_prefix (.inr (false_prefix p l)) (.inr (false_prefix q m)) h
      obtain ⟨h3,h4⟩ := unique_prefix (bits_initial l) (bits_initial m) h2
      exact congrArg₂ List.cons (Block.ext h1 h3) (ih h4)

end Bead
