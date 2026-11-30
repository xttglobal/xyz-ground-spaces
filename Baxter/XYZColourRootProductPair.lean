/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootScattering
import Baxter.XYZColourRootSeparation

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

theorem circle_neg (t : ℝ) : circleValue (-t)=(starRingEnd ℂ) (circleValue t) := by
  unfold circleValue
  rw [←Complex.exp_conj]
  congr 1
  simp [map_ofNat]

theorem circle_inverse (t : ℝ) : circleValue (-t)=(circleValue t)⁻¹ := by
  unfold circleValue
  rw [←Complex.exp_neg]
  congr 1; push_cast; ring

theorem scattering_unit {r : ℝ} (h0 : 0≤r) (h1 : r<1) (t : ℝ) :
    ‖scattering r (circleValue t)‖=1 := by
  rw [scattering,←rootPhase_scattering h0 h1]
  simp [Complex.norm_exp,Complex.mul_re]

private theorem pairs_prod_add {a : ℕ} (g : Fin (a+a) → ℂ)
    (hg : ∀ i,g i.rev=(starRingEnd ℂ) (g i)) :
    (∏ i,g i)=((∏ i,‖g i‖ : ℝ):ℂ) := by
  have idx (i : Fin a) : (Fin.castAdd a i.rev).rev=Fin.natAdd a i := by
    apply Fin.ext
    change (a+a)-((a-(i.val+1))+1)=a+i.val
    have := i.isLt
    omega
  have snd : (∏ i : Fin a,g (Fin.natAdd a i))=(starRingEnd ℂ) (∏ i : Fin a,g (Fin.castAdd a i)) := by
    simp_rw [←idx,hg]
    rw [←map_prod]
    exact congrArg (starRingEnd ℂ) (Equiv.prod_comp Fin.revPerm (fun i => g (Fin.castAdd a i)))
  rw [←norm_prod,Fin.prod_univ_add,snd,Complex.mul_conj,Complex.norm_real,
    Real.norm_of_nonneg (Complex.normSq_nonneg _)]

theorem reflected_prod_norm {n : ℕ} (g : Fin (2*n) → ℂ)
    (hg : ∀ i,g i.rev=(starRingEnd ℂ) (g i)) :
    (∏ i,g i)=((∏ i,‖g i‖ : ℝ):ℂ) := by
  revert g
  rw [two_mul]
  exact fun g hg => pairs_prod_add g hg

def rootNumerator (r t : ℝ) := (1-(r:ℂ)^2*circleValue t)/(1-circleValue t)
def rootReverse (r t : ℝ) := (circleValue t-(r:ℂ)^2)/(circleValue t-1)
def outerFactor (r t : ℝ) := -((scattering r (circleValue t))⁻¹)

private theorem gauss_conj (r t : ℝ) : rootNumerator r (-t)=(starRingEnd ℂ) (rootNumerator r t) := by
  simp only [rootNumerator,circle_neg,map_div₀,map_sub,map_pow,map_mul,map_one,Complex.conj_ofReal]

theorem rootReverse_reflection (r t : ℝ) : rootReverse r t=rootNumerator r (-t) := by
  let Y := circleValue t
  have nz : Y≠0 := Complex.exp_ne_zero _
  unfold rootReverse rootNumerator
  rw [circle_inverse]
  change (Y-(r:ℂ)^2)/(Y-1)=(1-(r:ℂ)^2*Y⁻¹)/(1-Y⁻¹)
  by_cases h : Y=1
  · simp [h]
  · have hz : 1-Y⁻¹≠0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr h))
    field_simp [sub_ne_zero.mpr h,hz,nz]

theorem outerFactor_product {m : ℕ} {r : ℝ} (hr : 0≤r) (h1 : r<1) (u : Fin (2*m) → ℝ)
    (reflRoots : ∀ i,u i.rev= -(u i)) : (∏ i,outerFactor r (u i))=1 := by
  have H (i) : outerFactor r (u i.rev)=(starRingEnd ℂ) (outerFactor r (u i)) := by
    simp [outerFactor,scattering,reflRoots,circle_neg]
  rw [reflected_prod_norm _ H]
  simp [outerFactor,scattering_unit hr h1]

theorem innerFactor_sum {n : ℕ} (r : ℝ) (v : Fin (2*n) → ℝ) (reflRoots : ∀ i,v i.rev= -(v i)) :
    (∏ i,rootReverse r (v i))+(∏ i,rootNumerator r (v i))=(rootProduct r v:ℂ) := by
  have H (i) : rootNumerator r (v i.rev)=(starRingEnd ℂ) (rootNumerator r (v i)) := by rw [reflRoots,gauss_conj]
  have same : (∏ i,rootReverse r (v i))=∏ i,rootNumerator r (v i) := by
    simp_rw [rootReverse_reflection,←reflRoots]
    exact Equiv.prod_comp Fin.revPerm (fun i => rootNumerator r (v i))
  rw [same,reflected_prod_norm _ H]
  simp only [rootNumerator,norm_div,rootProduct,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring

end Baxter.XYZ.Honeycomb.Bethe

