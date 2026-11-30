/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootPhase
import Mathlib.Topology.MetricSpace.Contracting

/-! Finite real nested root equations on the balanced three-colour
strip, written as a contraction near the crystal endpoint. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real
open scoped NNReal

abbrev Roots (m : ℕ) := (Fin (2*m) → ℝ) × (Fin m → ℝ)

def center {m : ℕ} (i : Fin m) : ℝ := π*(((i:ℕ):ℝ)+1/2-(m:ℝ)/2)/(m:ℝ)

def rootMean {m : ℕ} (u : Fin m → ℝ) : ℝ := (∑ i,u i)/(m:ℝ)

def updateRoots {m : ℕ} (r : ℝ) (w : Roots m) : Roots m :=
  (fun i => center i-(3/2)*phaseCorrection r (w.1 i)+
    rootMean (fun j => phaseCorrection (r^2) (w.1 i-w.1 j))-
    (1/2)*rootMean (fun j => phaseCorrection r (w.1 i-w.2 j)),
   fun i => center i-2*rootMean (fun j => phaseCorrection r (w.2 i-w.1 j))+
    rootMean (fun j => phaseCorrection (r^2) (w.2 i-w.2 j)))

private theorem mean_difference {m : ℕ} (hm : 0<m) (a b : Fin m → ℝ) (K : ℝ) (h : ∀ i,|a i-b i|≤K) :
    |rootMean a-rootMean b|≤K := by
  have pos : 0<(m:ℝ) := by exact_mod_cast hm
  rw [rootMean,rootMean,←sub_div,←Finset.sum_sub_distrib,abs_div,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp [mul_comm]))

private theorem phase_small {r : ℝ} (hr : 0≤r) (hb : r≤1/17) (a b : ℝ) :
    |phaseCorrection r a-phaseCorrection r b|≤|a-b|/8 := by
  have h1 : r<1 := by linarith
  have hconst : 2*r/(1-r)≤1/8 := (div_le_iff₀ (by linarith : 0<1-r)).mpr (by linarith)
  exact (phase_correction_lipschitz hr h1 a b).trans
    ((mul_le_mul_of_nonneg_right hconst (abs_nonneg _)).trans_eq (by ring))

private theorem mean_interaction {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17)
    (a b : ℝ) (u v : Fin m → ℝ) (D : ℝ) (h : |a-b|≤D) (g : ∀ i,|u i-v i|≤D) :
    |rootMean (fun i => phaseCorrection r (a-u i))-rootMean (fun i => phaseCorrection r (b-v i))|≤D/4 := by
  apply mean_difference hm
  intro j
  have inner : |(a-u j)-(b-v j)|≤2*D := by
    rw [show a-u j-(b-v j)=(a-b)-(u j-v j) from by ring]
    have H := abs_sub (a-b) (u j-v j)
    linarith [g j]
  linarith [phase_small hr hb (a-u j) (b-v j)]

theorem update_contracts {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    ContractingWith (3/4:ℝ≥0) (updateRoots (m:=m) r) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul (fun u v => ?_)⟩
  let D := dist u v
  have hd : 0≤D := dist_nonneg
  have u0 (i : Fin (2*m)) : |u.1 i-v.1 i|≤D :=
    (dist_le_pi_dist u.1 v.1 i).trans (le_max_left _ _)
  have u1 (i : Fin m) : |u.2 i-v.2 i|≤D :=
    (dist_le_pi_dist u.2 v.2 i).trans (le_max_right _ _)
  have hb2 : r^2≤1/17 := by nlinarith [mul_nonneg hr (show 0≤1-r by linarith)]
  have hm2 : 0<2*m := by omega
  change max (dist _ _) (dist _ _)≤(3/4:ℝ)*D
  apply max_le
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have h₀ := phase_small hr hb (u.1 i) (v.1 i)
    have h₁ := mean_interaction hm2 (sq_nonneg r) hb2 _ _ u.1 v.1 D (u0 i) u0
    have h₂ := mean_interaction hm hr hb _ _ u.2 v.2 D (u0 i) u1
    change |(center i-3/2*phaseCorrection r (u.1 i)+_-_)-(center i-3/2*phaseCorrection r (v.1 i)+_-_)|≤_
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₀).1,(abs_le.mp h₀).2,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
      (abs_le.mp h₂).1,(abs_le.mp h₂).2,u0 i]
  · apply (dist_pi_le_iff (by positivity)).mpr
    intro i
    have h₁ := mean_interaction hm2 hr hb _ _ u.1 v.1 D (u1 i) u0
    have h₂ := mean_interaction hm (sq_nonneg r) hb2 _ _ u.2 v.2 D (u1 i) u1
    change |(center i-2*_+_)-(center i-2*_+_)|≤_
    apply abs_le.mpr
    constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

def crystalBranch {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) : Roots m :=
  ContractingWith.fixedPoint _ (update_contracts hm hr hb)

theorem crystalBranch_fixed {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    updateRoots r (crystalBranch hm hr hb)=crystalBranch hm hr hb :=
  (update_contracts hm hr hb).fixedPoint_isFixedPt

theorem crystalBranch_zero {m : ℕ} (hm : 0<m) : crystalBranch hm (r:=0) le_rfl (by norm_num)=(center,center) := by
  rw [←crystalBranch_fixed]
  simp [updateRoots,phase_crystal,rootMean]

end Baxter.XYZ.Honeycomb.Bethe
