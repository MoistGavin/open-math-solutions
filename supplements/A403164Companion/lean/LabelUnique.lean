import LabelCycles
import InvolutionCount
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators

/-! Uniqueness of the layout, including empty gaps and empty corners. -/
namespace IncCycles.Placement
variable {α : Type*} [LinearOrder α] [Fintype α]
  {d : Bool} {l m : α → Role} {σ : Equiv.Perm α}

private theorem start_agree (o : Layout d l) (s : Links l σ)
    (o' : Layout d m) (s' : Links m σ) {x : α} (hx : l x = .A ∨ l x = .D) :
    m x = l x := by
  have caseA {u v : α → Role} (p : Layout d u) (a : Links u σ)
      (q : Layout d v) (b : Links v σ) (h : u x = .A) (k : v x = .D) : False := by
    obtain ⟨y,hy,_⟩ := q.labels .A rfl rfl
    have yx : y < x := q.less (by rw [hy,k]; cases d <;> decide)
    rcases (p.starts_iff a y).mp ((q.starts_iff b y).mpr (.inl hy)) with e|e
    · exact yx.ne (p.unique (by rw [e]; rfl) (e.trans h.symm))
    · exact yx.not_gt (p.less (by rw [e,h]; cases d <;> decide))
  have hy := (o'.starts_iff s' x).mp ((o.starts_iff s x).mpr hx)
  rcases hx with h|h <;> rcases hy with k|k
  · exact k.trans h.symm
  · exact (caseA o s o' s' h k).elim
  · exact (caseA o' s' o s k h).elim
  · exact k.trans h.symm

private theorem label_agree (o : Layout d l) (s : Links l σ)
    (o' : Layout d m) (s' : Links m σ) {x : α} (hx : tri (band (l x))) :
    m x = l x := by
  have step {y : α} (hy : tri (band (l y))) (e : m y = l y) :
      m (σ y) = l (σ y) := by
    rw [s'.spin_eq y (by rw [e]; exact hy),s.spin_eq y hy,e]
  have h₁ := s.spin_eq _ hx
  have ht : tri (band (l (σ x))) := by rw [h₁]; exact (tri_table d _ (o.active _) hx).1
  have h₂ := s.spin_eq _ ht
  have hw : tri (band (l (σ (σ x)))) := by rw [h₂]; exact (tri_table d _ (o.active _) ht).1
  have hit : ∀ u, tri (band u) → (u = .A ∨ u = .D) ∨
      (spin u = .A ∨ spin u = .D) ∨ (spin (spin u) = .A ∨ spin (spin u) = .D) := by decide
  have hc := (o.triple s x hx).1
  rcases hit _ hx with h|h|h
  · exact start_agree o s o' s' h
  · rw [← h₁] at h
    exact hc ▸ step hw (step ht (start_agree o s o' s' h))
  · rw [← h₁,← h₂] at h
    exact hc ▸ step hw (start_agree o s o' s' h)

private theorem between : ∀ d u v, live d u → live d v → row d u < row d v →
    tri (band u) ∨ tri (band v) ∨
    ∃ w, live d w ∧ tri (band w) ∧ row d u < row d w ∧ row d w < row d v := by decide

private theorem level_ge (o : Layout d l) (s : Links l σ)
    (o' : Layout d m) (s' : Links m σ) (x : α) : level d m x ≤ level d l x := by
  apply le_of_not_gt
  intro h
  rcases between d _ _ (o.active x) (o'.active x) h with t|t|⟨u,hu,t,h₁,h₂⟩
  · exact h.ne (congrArg (fun z => (row d z).val) (label_agree o s o' s' t).symm)
  · exact h.ne (congrArg (fun z => (row d z).val) (label_agree o' s' o s t))
  · obtain ⟨y,hy,_⟩ := o.labels _ hu t
    have e := (label_agree o s o' s' (show tri (band (l y)) by rw [hy]; exact t)).trans hy
    exact (o.less (x := x) (y := y) (by rw [hy]; exact h₁)).not_gt
      (o'.less (by rw [e]; exact h₂))

theorem unique (o : Layout d l) (s : Links l σ) (o' : Layout d m) (s' : Links m σ) :
    l = m := by
  have h : level d l = level d m := funext fun x =>
    le_antisymm (level_ge o' s' o s x) (level_ge o s o' s' x)
  funext x
  rw [← o.recover s x,← o'.recover s' x,h]

open scoped Classical

noncomputable def layouts (d : Bool) (n : ℕ) :
    (Σ l : Fin n → Role, {σ : Equiv.Perm (Fin n) // Matches d σ l}) ≃
    {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Increasing σ ∧ (starts σ).card = count d} := by
  let f := fun t : (Σ l : Fin n → Role, {σ : Equiv.Perm (Fin n) // Matches d σ l}) =>
    (⟨t.2.val,t.2.property.2.2,t.2.property.1.increasing t.2.property.2.1,
      t.2.property.1.num_starts t.2.property.2.1⟩ :
      {σ : Equiv.Perm (Fin n) // Avoids σ ∧ Increasing σ ∧ (starts σ).card = count d})
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨l,σ,h⟩ ⟨m,τ,k⟩ e
    have eq : σ = τ := congrArg Subtype.val e
    subst τ
    obtain rfl := unique h.1 h.2.1 k.1 k.2.1
    rfl
  · rintro ⟨σ,ha,hi,hs⟩
    obtain ⟨l,h⟩ := has_layout ha hi hs
    exact ⟨⟨l,σ,h⟩,rfl⟩

theorem split_layouts (n : ℕ) (d : Bool) :
    classCount n (count d) = ∑ l : Fin n → Role,
      Fintype.card {σ : Equiv.Perm (Fin n) // Matches d σ l} :=
  (Fintype.card_congr (layouts d n).symm).trans Fintype.card_sigma

end IncCycles.Placement
