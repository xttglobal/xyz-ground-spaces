/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootQuadrature

/-! Values of a monotone counting function at the root labels
supply all equal-mass cells required by finite empirical quadrature. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Set Finset

theorem counting_quadrature {m : ℕ} {a b w D : ℝ} (hw : 0<w) (hD : 0≤D)
    (F ρ f : ℝ → ℝ) (dF : ∀ t,HasDerivAt F (ρ t) t) (mono : StrictMono F)
    (cρ : Continuous ρ) (cf : Continuous f) (non : ∀ t∈Icc a b,0≤ρ t)
    (length : F b=F a+(m:ℝ)*w) (q : Fin m → ℝ)
    (labels : ∀ i,F (q i)=F a+((i.val:ℝ)+1/2)*w)
    (lip : ∀ x∈Icc a b,∀ y∈Icc a b,|f x-f y|≤D*|x-y|) :
    |(∫ x in a..b,f x*ρ x)-w*(∑ i,f (q i))|≤D*w*(b-a) := by
  classical
  have hab : a≤b := mono.le_iff_le.mp (by rw [length]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw.le))
  have cont : Continuous F := continuous_iff_continuousAt.mpr (fun x => (dF x).continuousAt)
  have nodes (j : ℕ) (hj : j≤m) : ∃ x∈Icc a b,F x=F a+(j:ℝ)*w := by
    apply intermediate_value_Icc hab cont.continuousOn
    constructor
    · linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hw.le]
    · rw [length]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (show (j:ℝ)≤m by exact_mod_cast hj) hw.le) _
  let B (j : ℕ) := if h : j≤m then (nodes j h).choose else b
  let Q (j : ℕ) := if h : j<m then q ⟨j,h⟩ else a
  have bval (j : ℕ) (hj : j≤m) : F (B j)=F a+(j:ℝ)*w := by
    simpa only [B,dif_pos hj] using (nodes j hj).choose_spec.2
  have bm (j : ℕ) (hj : j≤m) : B j∈Icc a b := by
    simpa only [B,dif_pos hj] using (nodes j hj).choose_spec.1
  have qval (j : ℕ) (hj : j<m) : F (Q j)=F a+((j:ℝ)+1/2)*w := by
    simpa only [Q,dif_pos hj] using labels ⟨j,hj⟩
  have bounds (i : ℕ) (hi : i<m) : Q i∈Icc (B i) (B (i+1)) := by
    constructor <;> apply mono.le_iff_le.mp <;>
      rw [qval i hi,bval _ (by omega)] <;> push_cast <;> linarith
  have sub (i : ℕ) (hi : i<m) : Icc (B i) (B (i+1))⊆Icc a b :=
    Icc_subset_Icc (bm i hi.le).1 (bm (i+1) hi).2
  have mass (i : ℕ) (hi : i<m) : (∫ x in B i..B (i+1),ρ x)=w := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) (cρ.intervalIntegrable _ _),
      bval i hi.le,bval (i+1) hi,Nat.cast_add,Nat.cast_one]
    ring
  have H := quantile_error m B Q w D hD ρ f cρ cf bounds mass
    (fun i hi x hx => non x (sub i hi hx)) (fun i hi x hx => lip x (sub i hi hx) _ (sub i hi (bounds i hi)))
  have e0 : B 0=a := mono.injective (by simpa using bval 0 (Nat.zero_le _))
  have em : B m=b := mono.injective ((bval m le_rfl).trans length.symm)
  rw [e0,em,←Fin.sum_univ_eq_sum_range] at H
  simpa only [Q,dif_pos (Fin.isLt _)] using H

end Baxter.XYZ.Honeycomb.Bethe
