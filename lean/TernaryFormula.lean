/-
Combine the ordered region with the finitely many patterns of zero
letter counts. This proves a formula for the whole generating series.
-/
import TernarySuffix

set_option autoImplicit false
noncomputable section
namespace TernaryPrefixes
open PowerSeries

def total : PS :=
  X*((E 1 0 + early 0) + X*(E 1 1 + X*F 1 1 1) + X*(waiting 0 + X*F 1 1 1))

def suffix : ℕ → ℕ → ℕ → PS
  | 0,0,0 => total
  | 0,0,1 => X*(waiting 0 + X*F 1 1 1)
  | 0,0,_+2 => 0
  | 0,1,0 => X*(E 1 1 + X*F 1 1 1)
  | 0,1,1 => X*F 1 1 1
  | 0,1,_+2 => 0
  | 0,_+2,_ => 0
  | a+1,0,0 => E (a+1) 0 + early a
  | a+1,0,1 => waiting a
  | _+1,0,_+2 => 0
  | a+1,b+1,0 => E (a+1) (b+1)
  | a+1,b+1,c+1 => F (a+1) (b+1) (c+1)

theorem suffix_eq (a b c : ℕ) :
    suffix a b c =
      if Viable ⟨a,b,c⟩ then
        (if Full ⟨a,b,c⟩ then 1 else 0) +
          X*(suffix (a+1) b c + suffix a (b+1) c + suffix a b (c+1))
      else 0 := by
  match a,b,c with
  | 0,0,0 => simp [suffix,total,Viable,Full]
  | 0,0,1 => simp [suffix,Viable,Full]
  | 0,0,c+2 =>
    rw [if_neg (show ¬Viable ⟨0,0,c+2⟩ by unfold Viable; dsimp; omega),suffix]
  | 0,1,0 => simp [suffix,Viable,Full]
  | 0,1,1 => simp [suffix,Viable,Full]
  | 0,1,c+2 =>
    rw [if_neg (show ¬Viable ⟨0,1,c+2⟩ by unfold Viable; dsimp; omega),suffix]
  | 0,b+2,c =>
    rw [if_neg (show ¬Viable ⟨0,b+2,c⟩ by unfold Viable; dsimp; omega),suffix]
  | a+1,0,0 => simpa [suffix,Viable,Full] using first_step a
  | a+1,0,1 => simpa [suffix,Viable,Full] using waiting_step a
  | a+1,0,c+2 =>
    rw [if_neg (show ¬Viable ⟨a+1,0,c+2⟩ by unfold Viable; dsimp; omega),suffix]
  | a+1,b+1,0 =>
    split
    · rename_i h
      have ab : b+1 ≤ a+1 := by simp only [Viable] at h; omega
      simpa [suffix,Full] using E_step ab
    · rename_i h
      have bad : a+1 < b+1 := by simp only [Viable] at h; omega
      exact E_out bad
  | a+1,b+1,c+1 =>
    split
    · rename_i h
      have ab : b+1 ≤ a+1 := by simp only [Viable] at h; omega
      have bc : c+1 ≤ b+1 := by simp only [Viable] at h; omega
      simpa [suffix,Full] using F_step ab bc
    · rename_i h
      have bad : a+1 < b+1 ∨ b+1 < c+1 := by simp only [Viable] at h; omega
      exact F_out bad

theorem checked_rules : Rules (fun v => suffix v.a v.b v.c) := by
  rintro ⟨a,b,c⟩
  exact suffix_eq a b c

theorem closed_form : gf = total := rules_gf checked_rules

theorem E_origin : E 0 0 = X*E 1 0 := by
  rw [E_step (le_refl _),E_out (a:=0) (b:=1) (by decide),F_out (.inr (by decide)),add_zero,add_zero]

theorem regroup :
    gf = F 0 0 0 * (1+X^2*(1+t)+2*X^3) - (1+X^2)*B 0 0 +
      (X*early 0 + X^2*waiting 0) := by
  rw [closed_form,total]
  have h : F 0 0 0 - B 0 0 = X*E 1 0 := E_origin
  have eq : E 1 1 = F 0 0 0 * (1+t) - B 0 0 := by
    simp only [E,F,B,show 1+1-1=1 by decide,
      show 1+1-0=2 by decide,pow_one]
    ring
  rw [eq,show F 1 1 1 = F 0 0 0 by rfl]
  linear_combination -h

end TernaryPrefixes
