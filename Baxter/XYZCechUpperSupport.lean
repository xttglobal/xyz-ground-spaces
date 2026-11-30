/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechMissingSupport
import Baxter.XYZCechPivot

namespace Baxter.XYZ.Cech

variable {x y n k : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

/-- Same-sublattice honeycomb faces have no spin in common. -/
theorem disjoint_faces (d g : Cell x y × Bool) (hs : g.2 = d.2) (hne : g ≠ d) :
    ∀ i j, numberedFace e g i ≠ numberedFace e d j := by
  rintro i j h
  have he := congrArg e h
  simp [numberedFace] at he
  rcases g with ⟨u,s⟩
  rcases d with ⟨v,t⟩
  change s=t at hs
  subst s
  apply hne
  cases t
  · exact Prod.ext (congrArg (fun j : Edge x y => j.1) he) rfl
  · exact Prod.ext (by simpa [Honeycomb.white_inverse] using congrArg whiteEnd he) rfl

theorem double_twist (S : Finset (Fin k)) (d : Cell x y × Bool)
    (h : ∀ v, (vertexOccupation index S v).val = doubleProfile d v) :
    spinTwist e index S = spinDegree (regularSpins e d) := by
  funext i
  rw [twist_subset]
  simp only [edgeLoad,sideOccupation,h]
  rcases d with ⟨u,_|_⟩
  · by_cases hu : (e i).1=u <;> simp [doubleProfile,regularSpins,blackWidth,spinDegree,hu,eq_comm]
    split <;> rfl
  · by_cases hu : whiteEnd (e i)=u <;> simp [doubleProfile,regularSpins,whiteWidth,spinDegree,hu,eq_comm]
    split <;> rfl

end Baxter.XYZ.Cech
