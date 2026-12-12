/-
Square and line coordinates for the triangular-lattice board of A403080.
A grid edge is oriented up or right and a diagonal edge down and right.
This records each undirected edge once.
-/
import DimerBoard

set_option autoImplicit false
namespace DiagonalDimers
namespace Square
abbrev Cell := ℕ × ℕ
abbrev Edge := Cell × Cell

def onBoard (n : ℕ) (v : Cell) := v.1 < 2*n ∧ v.2 < 2*n

def inLines (n : ℕ) (v : Cell) := v.2 < width n v.1

def diagonal (e : Edge) := e.2.1 = e.1.1+1 ∧ e.2.2 = e.1.2+1

def allowed (n : ℕ) (e : Edge) :=
  onBoard n e.1 ∧ onBoard n e.2 ∧
    ((e.1.1 = e.2.1+1 ∧ e.1.2 = e.2.2) ∨
     (e.1.1 = e.2.1 ∧ e.2.2 = e.1.2+1) ∨ diagonal e)

def sameLine (e : Edge) := e.1.1 = e.2.1

def along (n : ℕ) (e : Edge) :=
  inLines n e.1 ∧ inLines n e.2 ∧
    ((sameLine e ∧ e.2.2 = e.1.2+1) ∨
     (e.2.1 = e.1.1+1 ∧ Link n e.1.1 e.1.2 e.2.2))

def incident (e : Edge) (v : Cell) := e.1 = v ∨ e.2 = v

/-- Every edge is allowed and every vertex belongs to exactly one edge. -/
def Covers (B : Cell → Prop) (A : Edge → Prop) (S : Set Edge) :=
  (∀ e ∈ S, A e) ∧ ∀ v, B v → ∃! e, e ∈ S ∧ incident e v

def Matching (n : ℕ) (S : Set Edge) := Covers (onBoard n) (allowed n) S

def LineMatching (n : ℕ) (S : Set Edge) := Covers (inLines n) (along n) S

noncomputable def count (P : Edge → Prop) (S : Set Edge) := Nat.card {e : Edge // e ∈ S ∧ P e}

def toLine (n : ℕ) (v : Cell) : Cell := (2*n+v.2-v.1, min v.1 v.2)

def toBoard (n : ℕ) (v : Cell) : Cell := (v.2+(2*n-v.1), v.2+(v.1-2*n))

def changeEdge (f : Cell → Cell) (e : Edge) : Edge := (f e.1, f e.2)

theorem on_toLine {n : ℕ} {v : Cell} (h : onBoard n v) : inLines n (toLine n v) := by
  unfold onBoard at h
  simp only [inLines, toLine, width]
  omega

theorem on_toBoard {n : ℕ} {v : Cell} (h : inLines n v) : onBoard n (toBoard n v) := by
  unfold inLines width at h
  simp only [onBoard, toBoard]
  omega

theorem back_board {n : ℕ} {v : Cell} (h : onBoard n v) : toBoard n (toLine n v) = v := by
  unfold onBoard at h
  apply Prod.ext <;> simp only [toBoard, toLine] <;> omega

theorem back_line {n : ℕ} {v : Cell} (_h : inLines n v) : toLine n (toBoard n v) = v := by
  apply Prod.ext <;> simp only [toBoard, toLine] <;> omega

theorem legal_line {n : ℕ} {e : Edge} (h : allowed n e) : along n (changeEdge (toLine n) e) := by
  have h1 := on_toLine h.1
  have h2 := on_toLine h.2.1
  refine ⟨h1,h2,?_⟩
  simp only [allowed, onBoard, diagonal] at h
  simp only [inLines, toLine, width] at h1 h2
  simp only [sameLine, changeEdge, Link, toLine, width]
  rcases h.2.2 with h|h|h <;> omega

theorem legal_board {n : ℕ} {e : Edge} (h : along n e) : allowed n (changeEdge (toBoard n) e) := by
  refine ⟨on_toBoard h.1, on_toBoard h.2.1, ?_⟩
  simp only [along, sameLine, Link] at h
  simp only [changeEdge, toBoard, diagonal]
  rcases h.2.2 with h|h <;> omega

theorem direction {n : ℕ} {e : Edge} (h : allowed n e) :
    diagonal e ↔ sameLine (changeEdge (toLine n) e) := by
  simp only [allowed, onBoard, diagonal] at h
  simp only [sameLine, changeEdge, toLine, diagonal]
  omega

section Transport
variable {B B' : Cell → Prop} {A A' : Edge → Prop} {S : Set Edge} {f g : Cell → Cell}

theorem map_cover (h : Covers B A S)
    (bounds : ∀ e, A e → B e.1 ∧ B e.2)
    (edges : ∀ e, A e → A' (changeEdge f e))
    (back : ∀ v, B v → g (f v) = v)
    (inv : ∀ v, B' v → B (g v) ∧ f (g v) = v) :
    Covers B' A' (changeEdge f '' S) := by
  constructor
  · rintro _ ⟨e,he,rfl⟩
    exact edges e (h.1 e he)
  intro v hv
  obtain ⟨e,⟨he,he'⟩,uniq⟩ := h.2 _ (inv v hv).1
  refine ⟨changeEdge f e, ⟨⟨e,he,rfl⟩,?_⟩, ?_⟩
  · rcases he' with left|right
    · exact .inl ((congrArg f left).trans (inv v hv).2)
    · exact .inr ((congrArg f right).trans (inv v hv).2)
  · rintro _ ⟨⟨w,hw,rfl⟩,hi⟩
    apply congrArg (changeEdge f)
    apply uniq
    refine ⟨hw, ?_⟩
    have hb := bounds w (h.1 w hw)
    rcases hi with hl|hr
    · exact .inl ((back _ hb.1).symm.trans (congrArg g hl))
    · exact .inr ((back _ hb.2).symm.trans (congrArg g hr))

theorem map_back (h : Covers B A S) (bounds : ∀ e, A e → B e.1 ∧ B e.2)
    (back : ∀ v, B v → g (f v) = v) :
    changeEdge g '' (changeEdge f '' S) = S := by
  have eq : ∀ e ∈ S, changeEdge g (changeEdge f e) = e := by
    intro e he
    have hb := bounds _ (h.1 e he)
    simp only [changeEdge, back _ hb.1, back _ hb.2, Prod.mk.eta]
  apply Set.ext
  intro e
  constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩
    rwa [eq u hu]
  · intro he
    exact ⟨_,⟨e,he,rfl⟩,eq e he⟩

end Transport

variable {n : ℕ} {S : Set Edge}

theorem into_lines (h : Matching n S) : LineMatching n (changeEdge (toLine n) '' S) :=
  map_cover h (fun _ he => ⟨he.1,he.2.1⟩) (fun _ he => legal_line he)
    (fun _ hv => back_board hv) (fun _ hv => ⟨on_toBoard hv, back_line hv⟩)

theorem into_square (h : LineMatching n S) : Matching n (changeEdge (toBoard n) '' S) :=
  map_cover h (fun _ he => ⟨he.1,he.2.1⟩) (fun _ he => legal_board he)
    (fun _ hv => back_line hv) (fun _ hv => ⟨on_toLine hv, back_board hv⟩)

theorem back_of_square (h : Matching n S) :
    changeEdge (toBoard n) '' (changeEdge (toLine n) '' S) = S :=
  map_back h (fun _ he => ⟨he.1,he.2.1⟩) (fun _ hv => back_board hv)

theorem back_of_lines (h : LineMatching n S) :
    changeEdge (toLine n) '' (changeEdge (toBoard n) '' S) = S :=
  map_back h (fun _ he => ⟨he.1,he.2.1⟩) (fun _ hv => back_line hv)

theorem change_count (h : Matching n S) :
    count diagonal S = count sameLine (changeEdge (toLine n) '' S) := by
  let push : {e : Edge // e ∈ S ∧ diagonal e} →
      {e : Edge // e ∈ changeEdge (toLine n) '' S ∧ sameLine e} :=
    fun e => ⟨_,⟨e.val,e.property.1,rfl⟩,(direction (h.1 _ e.property.1)).mp e.property.2⟩
  apply Nat.card_congr
  apply Equiv.ofBijective push
  constructor
  · intro u v huv
    have a := h.1 _ u.property.1
    have b := h.1 _ v.property.1
    have z : changeEdge (toLine n) u.val = changeEdge (toLine n) v.val :=
      congrArg Subtype.val huv
    have m := congrArg (changeEdge (toBoard n)) z
    simpa only [changeEdge, back_board a.1, back_board a.2.1, back_board b.1, back_board b.2.1,
      Prod.mk.eta, Subtype.val_inj] using m
  · rintro ⟨_,⟨e,he,rfl⟩,hh⟩
    exact ⟨⟨e,he,(direction (h.1 _ he)).mpr hh⟩, rfl⟩

def MaxSquare (n : ℕ) := {S : Set Edge // Matching n S ∧ count diagonal S = 2*n*(n-1)}
def MaxLines (n : ℕ) := {S : Set Edge // LineMatching n S ∧ count sameLine S = 2*n*(n-1)}

noncomputable def translate (n : ℕ) : MaxSquare n ≃ MaxLines n where
  toFun S := ⟨_, into_lines S.property.1, (change_count S.property.1).symm.trans S.property.2⟩
  invFun S := by
    have h := into_square S.property.1
    refine ⟨_, h, ?_⟩
    rw [change_count h, back_of_lines S.property.1, S.property.2]
  left_inv S := Subtype.ext (back_of_square S.property.1)
  right_inv S := Subtype.ext (back_of_lines S.property.1)
end Square
end DiagonalDimers
