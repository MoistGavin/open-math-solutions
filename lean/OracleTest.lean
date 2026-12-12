import OracleAlign

namespace LatticeTransitivity.Oracle

open Set

variable {d : ℕ}

instance (f : Input d) (p c k : ℕ) : Decidable (Rejected f p c k) := by
  unfold Rejected
  infer_instance

instance (f : Input d) (p c b : ℕ) : Decidable (Earlier f p c b) := by
  unfold Earlier
  infer_instance

instance (f : Input d) (p c b : ℕ) : Decidable (Starts f p c b) := by
  unfold Starts
  infer_instance

instance (f : Input d) (u : Lattice d) (B : ℕ) : Decidable (LiveLine f u B) := by
  unfold LiveLine
  infer_instance

instance (f : Input d) (p c b B : ℕ) : Decidable (LivePrime f p c b B) := by
  unfold LivePrime
  infer_instance

instance (f : Input d) (i : Label d) (z t : Lattice d) : Decidable (LocalRule f i z t) := by
  cases i with
  | inl u =>
    change Decidable (LiveLine f u (budget z t) → det u z = det u t → z = t)
    infer_instance
  | inr j =>
    let p := (components j).1
    let c := (components j).2.1
    let b := (components j).2.2
    change Decidable (p.Prime → LivePrime f p c b (budget z t) →
      character d p c z = character d p c t)
    infer_instance

instance (A : Finset (Lattice d)) (i : Label d) (z : Lattice d) :
    Decidable (Mark (A : Set (Lattice d)) i z) := by
  change Decidable (z ∈ A ∧ z + step i ∈ A ∧ z + step i + step i ∈ A)
  infer_instance

/-- Recover the only possible label of a marker with specified first two points. -/
def readLabel (z w : Lattice d) : Label d :=
  (Encodable.decode (α := Label d) (w 0 - z 0 - 1).toNat).getD (.inr 0)

@[simp] theorem readLabel_step (z : Lattice d) (i : Label d) :
    readLabel z (z + step i) = i := by
  have hd : ((z + step i) 0 - z 0 - 1).toNat = Encodable.encode i := by
    simp only [Pi.add_apply, step]
    omega
  rw [readLabel, hd, Encodable.encodek]
  rfl

def FiniteTest (f : Input d) (A : Finset (Lattice d)) : Prop :=
  ∀ z ∈ A, ∀ w ∈ A, ∀ t ∈ A,
    Mark ↑A (readLabel z w) z → Mark ↑A (readLabel z w) t →
      LocalRule f (readLabel z w) z t

instance (f : Input d) (A : Finset (Lattice d)) : Decidable (FiniteTest f A) := by
  unfold FiniteTest
  infer_instance

theorem finite_test_iff (f : Input d) (A : Finset (Lattice d)) :
    FiniteTest f A ↔ Valid f ↑A := by
  constructor
  · intro h i z t hz ht
    have he := h z hz.1 (z + step i) hz.2.1 t ht.1
    rw [readLabel_step] at he
    exact he hz ht
  · exact fun h z _ w _ t _ => h (readLabel z w) z t

/-- The finite pattern with ones on A and zeros on B occurs in X. -/
def Occurs (X : Set (Config d Bool)) (A B : Finset (Lattice d)) : Prop :=
  ∃ x ∈ X, (∀ z ∈ A, x z = true) ∧ (∀ t ∈ B, x t = false)

/-- An executable finite-pattern test taking only the spectrum oracle and two
finite sets, giving the required positions of ones and zeros. -/
def accepts (f : Input d) (A B : Finset (Lattice d)) : Bool :=
  if f 0 then decide (A = ∅) else decide (Disjoint A B ∧ FiniteTest f A)

/-- The requested shift, including the singleton case. -/
def output (f : Input d) : Set (Config d Bool) :=
  if f 0 then {fun _ => false} else space f

theorem output_subshift (f : Input d) : Subshift (output f) := by
  unfold output
  split
  · refine ⟨singleton_nonempty _, isClosed_singleton, ?_⟩
    rintro z x (rfl : x = fun _ => false)
    rfl
  · exact subshift f

theorem accepts_iff (f : Input d) (A B : Finset (Lattice d)) :
    accepts f A B = true ↔ Occurs (output f) A B := by
  unfold accepts output
  by_cases hz : f 0 = true
  · rw [if_pos hz, if_pos hz, decide_eq_true_eq]
    constructor
    · rintro rfl
      exact ⟨fun _ => false, rfl, by simp, fun _ _ => rfl⟩
    · rintro ⟨x, (rfl : x = fun _ => false), hx, _⟩
      apply Finset.eq_empty_of_forall_notMem
      intro z h
      exact Bool.false_ne_true (hx z h)
  · rw [if_neg hz, if_neg hz, decide_eq_true_eq, finite_test_iff]
    constructor
    · rintro ⟨hab, ha⟩
      refine ⟨word ↑A, ?_, ?_, ?_⟩
      · change Valid f (supp (word ↑A))
        rwa [supp_word]
      · intro z h
        change z ∈ supp (word ↑A)
        rwa [supp_word]
      · intro t ht
        have he : t ∉ A := fun h => Finset.disjoint_left.mp hab h ht
        simp [word, he]
    · rintro ⟨x, hx, ha, hb⟩
      refine ⟨Finset.disjoint_left.mpr ?_, Valid.mono hx (fun z h => ha z h)⟩
      intro z hz ht
      exact Bool.false_ne_true ((hb z ht).symm.trans (ha z hz))

theorem output_spectrum (f : Input d) (h : SpectrumForm (setOfInput f)) :
    spectrum (output f) = setOfInput f := by
  unfold output
  split
  · rename_i hz
    have hs : setOfInput f = univ := by
      rcases h with h | ⟨D, χ, he⟩
      · exact h
      · have hf : (0 : Lattice d) ∈ setOfInput f := hz
        rw [he] at hf
        exact (hf.1 rfl).elim
    rw [hs]
    apply eq_univ_of_forall
    rintro v U V ⟨_, x, (rfl : x = fun _ => false), hu⟩
      ⟨_, y, (rfl : y = fun _ => false), hv⟩
    exact ⟨1, one_pos, fun _ => false, rfl, hu, hv⟩
  · rename_i hz
    ext v
    exact ⟨trans_imp h hz, fun hv => trans_of_input (fun he => hz (he ▸ hv)) hv⟩

/-- Uniform realization from a membership oracle, with a certified executable
algorithm deciding the entire finite-pattern language of the realization. -/
theorem uniform_realization (f : Input d) (h : SpectrumForm (setOfInput f)) :
    Subshift (output f) ∧ spectrum (output f) = setOfInput f ∧
      ∀ A B, accepts f A B = true ↔ Occurs (output f) A B :=
  ⟨output_subshift f, output_spectrum f h, accepts_iff f⟩

end LatticeTransitivity.Oracle

namespace LatticeTransitivity

open Oracle

/-- Combined answer in every positive rank. The first assertion classifies all
spectra over finite discrete alphabets. The second gives one uniform binary
construction from the membership function and decides its finite patterns. -/
theorem classification_and_algorithm (d : ℕ) :
    (∀ S : Set (Lattice d), Realizable S ↔ SpectrumForm S) ∧
    (∀ f : Input d, Realizable (setOfInput f) →
      Subshift (output f) ∧ spectrum (output f) = setOfInput f ∧
      ∀ A B, accepts f A B = true ↔ Occurs (output f) A B) :=
  ⟨classification, fun f h => uniform_realization f ((classification _).mp h)⟩

end LatticeTransitivity
