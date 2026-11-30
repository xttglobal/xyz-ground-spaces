/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechOccupationMoves
import Baxter.XYZCechSubsetProfile
import Baxter.XYZCechMixed

namespace Baxter.XYZ.Cech

variable {x y n k : ℕ}
variable (e : Fin n ≃ Edge x y) (index : Fin k ≃ (Cell x y × Bool) × Bool)

/-- The three regular spins at a mixed target belong to the omitted face. -/
def regularSpins (d : Cell x y × Bool) (i : Fin n) : Bool := decide (rowWidth e d i = 1)

theorem outside_hole (hx : 2 ≤ x) (hy : 2 ≤ y) (d : Cell x y × Bool) :
    ∃ u : Cell x y × Bool, u.2 ≠ d.2 ∧ ∀ j, regularSpins e d (numberedFace e u j) = false := by
  letI : Nontrivial (ZMod x) := ZMod.nontrivial_iff.mpr (by omega)
  letI : Nontrivial (ZMod y) := ZMod.nontrivial_iff.mpr (by omega)
  rcases d with ⟨⟨a,b⟩,_|_⟩
  · refine ⟨((a-1,b-1),true),by simp,?_⟩
    intro j
    fin_cases j <;> simp [regularSpins,numberedFace,rowWidth,honeycombFace,Matrix.cons_val,Prod.ext_iff]
  · refine ⟨((a+1,b+1),false),by simp,?_⟩
    intro j
    fin_cases j <;> simp [regularSpins,numberedFace,rowWidth,honeycombFace,Matrix.cons_val,Prod.ext_iff]

theorem sum_rowWidth (d : Cell x y × Bool) : (∑ i, rowWidth e d i) = 3 := by
  classical
  let f := numberedFace e d
  have h (i : Fin n) : rowWidth e d i = if i ∈ Finset.univ.map f then 1 else 0 := by
    have hi (j) : i = f j ↔ e i = honeycombFace d j := e.eq_symm_apply
    have hr : i ∈ Finset.univ.map f ↔ i = f 0 ∨ i = f 1 ∨ i = f 2 := by
      constructor
      · rintro h
        obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
        fin_cases j <;> tauto
      · rintro (rfl|rfl|rfl) <;> exact Finset.mem_map.mpr ⟨_,Finset.mem_univ _,rfl⟩
    simp only [rowWidth,hr,hi]
  simpa [h] using Finset.card_image_of_injective (s := Finset.univ) f.injective

theorem mixedQ_regular (d : Cell x y × Bool) : mixedQ (regularSpins e d) = (n:ℤ)-3 := by
  have he (i : Fin n) :
      (if regularSpins e d i then (0:ℤ) else 1) + rowWidth e d i = 1 := by
    simp [regularSpins,rowWidth]
    split <;> simp
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => he i)
  simp only [Finset.sum_add_distrib, ← Nat.cast_sum, sum_rowWidth, Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at H
  unfold mixedQ
  omega

theorem hole_twist (S : Finset (Fin k)) (d : Cell x y × Bool)
    (h : ∀ v, (vertexOccupation index S v).val = holeProfile d v) :
    spinTwist e index S = mixedDegree (regularSpins e d) (fun _ => false) := by
  funext i
  rw [twist_subset]
  simp only [edgeLoad,sideOccupation,h]
  rcases d with ⟨u,_|_⟩
  · by_cases hu : (e i).1=u <;>
      simp [holeProfile,regularSpins,blackWidth,mixedDegree,spinDegree,hu,eq_comm]
    split <;> rfl
  · by_cases hu : whiteEnd (e i)=u <;>
      simp [holeProfile,regularSpins,whiteWidth,mixedDegree,spinDegree,hu,eq_comm]
    split <;> rfl

end Baxter.XYZ.Cech
