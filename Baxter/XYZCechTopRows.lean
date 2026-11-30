/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechTopComparison
import Baxter.XYZKagomeCechExterior

/-! The entire ordinary top row of the exterior complex, with
its signed maps induced before passing to Laurent boundary quotients. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {x y n k : ℕ} (e : Fin n ≃ Edge x y)

def topRowBetween (z : ℂ) (u : Cell x y × Bool) (p : Bool)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u)) :
    Top d →ₗ[ℂ] Top d' :=
  ∑ j : Triple, rows z p j • multiplyTop d d' (fun i => (rowPower e u j i : ℤ))
    (fun i => ⟨by positivity,by
      rw [hw]
      exact Int.add_le_add_left (Int.ofNat_le.mpr (rowPower_le e u j i)) _⟩)

theorem topRowBetween_mk (z : ℂ) (u : Cell x y × Bool) (p : Bool)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u)) (v : Laurent (Fin n)) :
    topRowBetween e z u p d d' hw (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (equation z (numberedFace e u) p v) := by
  have hr := rowPower_exponent e u
  change _ = (LinearMap.range (lastBoundary d')).mkQ _
  simp [topRowBetween,multiplyTop_mk,equation,LinearMap.sum_apply,hr,Submodule.mkQ_apply]

theorem topSample_row (z : ℂ) (u : Cell x y × Bool) (p : Bool)
    (d d' : LaurentIndex n) (hw : d' = addPowers d (rowWidth e u)) (v : (laurentColumn d).space) :
    topSample _ (rowBetween e z u p d d' hw v) = topRowBetween e z u p d d' hw (topSample _ v) := by
  change Submodule.Quotient.mk (sample _ _ _) = topRowBetween _ _ _ _ _ _ _ (Submodule.Quotient.mk _)
  rw [topRowBetween_mk,sample_rowBetween]

variable (index : Fin k → (Cell x y × Bool) × Bool) (z : ℂ)

def topExterior : SubsetRows (Fin k) where
  term S := ModuleCat.of ℂ (Top (spinTwist e index S))
  row S i hi := topRowBetween e z (index i).1 (index i).2 _ _ (spinTwist_insert e index S i hi)
  commute S i j hi hj hne v := by
    choose c hc using fun T => topSample_onto_cycles (spinTwist e index T) (v T)
    have H := (physicalSubsetRows e index z).commute S hi hj hne (fun T => (c T).val)
    have HH := congrArg (topSample (spinTwist e index S)) H
    simp only [physicalSubsetRows] at HH
    rw [topSample_row,topSample_row,topSample_row,topSample_row,hc,hc] at HH
    exact HH

def topFamilyMap : (physicalSubsetRows e index z).family →ₗ[ℂ] (topExterior e index z).family :=
  LinearMap.pi (fun S => (topSample (spinTwist e index S)).comp (LinearMap.proj S))

theorem topFamilyMap_chain (v : (physicalSubsetRows e index z).family) :
    topFamilyMap e index z ((physicalSubsetRows e index z).boundary v) =
      (topExterior e index z).boundary (topFamilyMap e index z v) := by
  funext S
  change topSample _ ((physicalSubsetRows e index z).boundary v S) = _
  rw [SubsetRows.boundary_apply,SubsetRows.boundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈S
  · simp [SubsetRows.summand,hi]
    rfl
  · simp only [SubsetRows.summand,dif_neg hi,LinearMap.smul_apply,LinearMap.comp_apply,
      LinearMap.proj_apply,map_smul]
    exact congrArg (insertionSign S i • ·) (topSample_row e z _ _ _ _ _ _)

end Baxter.XYZ.Cech
