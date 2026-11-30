/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOccupation
import Baxter.XYZKagomeCechExterior
import Baxter.XYZMatchingGeometry

noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

theorem blackWidth (u : Cell x y) (i : Fin n) :
    rowWidth e (u,false) i = if u = (e i).1 then 1 else 0 := by
  have h (j : Fin 3) : honeycombFace (u,false) j = (u,j) := by fin_cases j <;> rfl
  unfold rowWidth
  simp only [h]
  have h' : (e i = (u,0) ∨ e i = (u,1) ∨ e i = (u,2)) ↔ u = (e i).1 := by
    rcases he : e i with ⟨a,j⟩
    fin_cases j <;> simp [eq_comm]
  simp only [h']

theorem whiteWidth (u : Cell x y) (i : Fin n) :
    rowWidth e (u,true) i = if u = whiteEnd (e i) then 1 else 0 := by
  have H : (∃ j, e i = honeycombFace (u,true) j) ↔ u = whiteEnd (e i) := by
    constructor
    · rintro ⟨j,hj⟩
      rw [hj,Honeycomb.white_inverse]
    · rintro rfl
      exact ⟨(e i).2,(Honeycomb.black_inverse _).symm⟩
  unfold rowWidth
  congr 1
  rw [← H]
  apply propext
  constructor
  · rintro (h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨a,ha⟩
    fin_cases a <;> tauto


theorem twist_subset (S : Finset (Fin k)) (i : Fin n) :
    spinTwist e index S i =
      1 - (edgeLoad (sideOccupation index S false) (sideOccupation index S true) (e i) : ℤ) := by
  classical
  let b : Cell x y × Bool := ((e i).1,false)
  let w : Cell x y × Bool := (whiteEnd (e i),true)
  have width (u : Cell x y × Bool) : (rowWidth e u i : ℤ) =
      (if u=b then 1 else 0) + (if u=w then 1 else 0) := by
    rcases u with ⟨u,_|_⟩
    · simp [b,w,blackWidth,apply_ite]
    · simp [b,w,whiteWidth,apply_ite]
  change spinTwist e index S i = 1 - ((vertexOccupation index S b).val + (vertexOccupation index S w).val : ℕ)
  induction S using Finset.induction_on with
  | empty => simp [spinTwist,vertexOccupation]
  | insert j S hj ih =>
    have hb := occupation_insert index S j hj b
    have hw := occupation_insert index S j hj w
    have he := congrFun (spinTwist_insert e index S j hj) i
    change spinTwist e index S i = spinTwist e index (insert j S) i + (rowWidth e (index j).1 i : ℤ) at he
    rw [width] at he
    by_cases h₁ : (index j).1=b <;> by_cases h₂ : (index j).1=w
    · simp only [if_pos h₁,if_pos h₂] at he hb hw
      omega
    · simp only [if_pos h₁,if_neg h₂] at he hb hw
      omega
    · simp only [if_neg h₁,if_pos h₂] at he hb hw
      omega
    · simp only [if_neg h₁,if_neg h₂] at he hb hw
      omega

end Baxter.XYZ.Cech
