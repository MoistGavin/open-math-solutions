import Layouts

/-! The prescribed labels identify exactly the increasing triangles.
The remaining orbits are involutive. -/
namespace IncCycles.Placement
open Grid

variable {α : Type*} [LinearOrder α] {d : Bool} {l : α → Role} {σ : Equiv.Perm α}

def count (d : Bool) : ℕ := if d then 2 else 1

theorem tri_table : ∀ d u, live d u → tri (band u) →
    tri (band (spin u)) ∧ spin (spin (spin u)) = u ∧
    (row d u < row d (spin u) ∨ row d (spin u) < row d (spin (spin u))) ∧
    ((row d u < row d (spin u) ∧ row d (spin u) < row d (spin (spin u))) ↔
      (u = .A ∨ u = .D)) := by decide

theorem Layout.triple (o : Layout d l) (s : Links l σ) (x : α) (ht : tri (band (l x))) :
    σ (σ (σ x)) = x ∧ (x < σ x ∨ σ x < σ (σ x)) ∧
    (x < σ x ∧ σ x < σ (σ x) ↔ (l x = .A ∨ l x = .D)) := by
  obtain ⟨ht',hc,hd,he⟩ := tri_table d _ (o.active x) ht
  have h₁ := s.spin_eq x ht
  have ht₁ : tri (band (l (σ x))) := h₁.symm ▸ ht'
  have h₂ := s.spin_eq (σ x) ht₁
  have ht₂ := (tri_table d _ (o.active _) ht₁).1
  have h₃ := s.spin_eq (σ (σ x)) (h₂.symm ▸ ht₂)
  have order (a b : α) (ha : tri (band (l a))) :
      a < b ↔ row d (l a) < row d (l b) := by
    refine ⟨fun hab => lt_of_le_of_ne (o.ordered hab.le) ?_,o.less⟩
    intro eq
    have e := (role_table d _ (o.active a)).2.2.2 _ (o.active b) eq ha
    exact hab.ne (o.unique ha e)
  refine ⟨?_,?_,?_⟩
  · apply Eq.symm
    apply o.unique ht
    rw [h₃,h₂,h₁,hc]
  · rw [order x (σ x) ht,order (σ x) (σ (σ x)) ht₁,h₂,h₁]
    exact hd
  · rw [order x (σ x) ht,order (σ x) (σ (σ x)) ht₁,h₂,h₁]
    exact he

variable [Fintype α]

theorem Layout.starts_iff (o : Layout d l) (s : Links l σ) (x : α) :
    x ∈ starts σ ↔ l x = .A ∨ l x = .D := by
  rw [mem_starts]
  by_cases ht : tri (band (l x))
  · obtain ⟨he,_,hh⟩ := o.triple s x ht
    exact ⟨fun g => hh.mp ⟨g.ab,g.bc⟩,fun h => ⟨(hh.mpr h).1,(hh.mpr h).2,rfl,rfl,he⟩⟩
  · constructor
    · intro g
      exact False.elim ((lt_trans g.ab g.bc).ne (s.back x (Bool.eq_false_iff.mpr ht)).symm)
    · rintro (h|h) <;> rw [h] at ht <;> contradiction

theorem Layout.increasing (o : Layout d l) (s : Links l σ) : Increasing σ := by
  intro x hd y hy
  have e : (σ (σ (σ x)) = x ∨ σ (σ (σ x)) = σ x) ∧ σ x ≤ σ (σ x) := by
    by_cases ht : tri (band (l x))
    · obtain ⟨he,ha,_⟩ := o.triple s x ht
      exact ⟨.inl he,(ha.resolve_left hd.not_gt).le⟩
    · rw [s.back x (Bool.eq_false_iff.mpr ht)]
      exact ⟨.inr rfl,hd.le⟩
  obtain ⟨k,rfl⟩ := hy.exists_nat_pow_eq
  clear hy
  have mem : (σ^k) x = x ∨ (σ^k) x = σ x ∨ (σ^k) x = σ (σ x) := by
    induction k with
    | zero => exact .inl rfl
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply]
      rcases ih with h|h|h
      · exact .inr (.inl (congrArg σ h))
      · exact .inr (.inr (congrArg σ h))
      · rw [h]
        exact e.1.imp_right Or.inl
  rcases mem with h|h|h
  · rw [h]; exact hd.le
  · rw [h]
  · rw [h]; exact e.2

theorem Layout.num_starts (o : Layout d l) (s : Links l σ) :
    (starts σ).card = count d := by
  obtain ⟨a,ha,ua⟩ := o.labels .A rfl rfl
  cases d with
  | false =>
    apply Finset.card_eq_one.mpr
    refine ⟨a,Finset.ext fun x => ?_⟩
    rw [o.starts_iff s,Finset.mem_singleton]
    refine ⟨?_,fun h => .inl (h.symm ▸ ha)⟩
    rintro (h|h)
    · exact ua x h
    · have hx := o.active x
      rw [h] at hx
      contradiction
  | true =>
    obtain ⟨b,hb,ub⟩ := o.labels .D rfl rfl
    apply Finset.card_eq_two.mpr
    have hn : a ≠ b := by intro h; rw [h,hb] at ha; contradiction
    refine ⟨a,b,hn,Finset.ext fun x => ?_⟩
    rw [o.starts_iff s,Finset.mem_insert,Finset.mem_singleton]
    exact ⟨Or.imp (ua x) (ub x),Or.imp (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩

theorem has_layout (ha : Avoids σ) (hi : Increasing σ) (hs : (starts σ).card = count d) :
    ∃ l, Matches d σ l := by
  cases d with
  | false =>
    obtain ⟨a,h⟩ := Finset.card_eq_one.mp hs
    have t := mem_starts.mp (show a ∈ starts σ by simp [h])
    have f := single_frame t (off_involutive ha hi _ (by
      intro x hx
      rw [h,Finset.mem_singleton] at hx
      subst x
      simp))
    exact ⟨_,from_frame (d := false) f ((one_iff f).mp ha).1.allowed ha⟩
  | true =>
    obtain ⟨x,y,hne,h⟩ := Finset.card_eq_two.mp hs
    obtain ⟨a,b,hab,he⟩ : ∃ a b, a < b ∧ starts σ = {a,b} := by
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · exact ⟨x,y,hlt,h⟩
      · exact ⟨y,x,hlt,h.trans (Finset.pair_comm _ _)⟩
    have t := mem_starts.mp (show a ∈ starts σ by simp [he])
    have u := mem_starts.mp (show b ∈ starts σ by simp [he])
    obtain ⟨_,_,h₁,_,h₂⟩ := two_order ha t u hab
    have f := double_frame t u hab h₁ h₂ (off_involutive ha hi _ (by
      intro w hw
      rw [he,Finset.mem_insert,Finset.mem_singleton] at hw
      rcases hw with rfl|rfl <;> simp))
    exact ⟨_,from_frame (d := true) f ((two_iff f).mp ha).allowed ha⟩

end IncCycles.Placement
