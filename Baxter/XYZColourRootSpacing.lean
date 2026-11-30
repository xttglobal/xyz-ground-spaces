/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootSingularity
import Baxter.XYZColourRootLabels
import Baxter.XYZColourRootDerivativeBounds
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem second_root_chord {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w : Roots m} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ t,0<derivativeSecond r w t) {M : ℝ} (bound : ∀ t,derivativeSecond r w t≤M) (i : Fin m) :
    4*|((i.val:ℝ)+1/2)-(m:ℝ)/2|/(3*m)≤M*‖1-circleValue (w.2 i)‖ := by
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have nz := mp.ne'
  have mono := strictMono_of_deriv_pos (fun t => (count_derivatives hm hr h1 w t).2.deriv.symm ▸ pos t)
  have ⟨_,_,left,right⟩ := counts_endpoints hm r symm
  have value : countSecond r w (w.2 i)=(((i.val:ℝ)+1/2)-(m:ℝ)/2)*(π/(3*m)) := by
    rw [(counts_labels hm symm eqs).2,left]; field_simp [nz]; ring
  have idx : (i.val:ℝ)+1≤m := by exact_mod_cast i.isLt
  have node : |w.2 i|≤π/2 := by
    apply abs_le.mpr
    constructor <;> apply mono.le_iff_le.mp
    · rw [left,value]; field_simp [mp]; nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) i.val)]
    · rw [right,value]; field_simp [mp]; nlinarith [mul_le_mul_of_nonneg_left idx pi_pos.le]
  have z : countSecond r w 0=0 := by
    have e := (counts_odd symm r 0).2
    rw [neg_zero] at e
    linarith
  have lip := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (count_derivatives hm hr h1 w x).2.differentiableAt)
    (fun x _ => show ‖deriv (countSecond r w) x‖≤M by rw [(count_derivatives hm hr h1 w x).2.deriv,Real.norm_eq_abs,abs_of_pos (pos x)]; exact bound x)
    (Set.mem_univ (w.2 i)) (Set.mem_univ 0)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,z,zero_sub,abs_neg,zero_sub,abs_neg,value,abs_mul,
    abs_of_pos (show 0<π/(3*(m:ℝ)) by positivity)] at lip
  have Mpos := (pos 0).trans_le (bound 0)
  have jordan := mul_abs_le_abs_sin node
  rw [circle_chord]
  calc
    _=(4/π)*(|((i.val:ℝ)+1/2)-(m:ℝ)/2| *(π/(3*m))) := by field_simp [pi_ne_zero,nz]
    _≤(4/π)*(M*|w.2 i|) := mul_le_mul_of_nonneg_left lip (by positivity)
    _=(2*M)*((2/π)*|w.2 i|) := by ring
    _≤(2*M)*|sin (w.2 i)| := mul_le_mul_of_nonneg_left jordan (by positivity)
    _=M*(2*|sin (w.2 i)|) := by ring

end Baxter.XYZ.Honeycomb.Bethe
