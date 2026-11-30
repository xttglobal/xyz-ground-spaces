/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCounting
import Baxter.XYZColourRootMoments
import Baxter.XYZColourRootLabels
import Baxter.XYZColourRootStability

/-! Finite empirical Fourier discrepancy for the nested roots. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Set

theorem wave_lipschitz (k : ℕ) (θ x y : ℝ) :
    |testWave (k+1) θ x-testWave (k+1) θ y|≤2*((k:ℝ)+1)*|x-y| := by
  apply (abs_cos_sub_cos_le _ _).trans
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_one,add_sub_add_right_eq_sub,←mul_sub,abs_mul,
    abs_of_nonneg (show 0≤2*((k:ℝ)+1) by positivity),le_refl]

theorem finite_mode_discrepancy {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w : Roots m} (symm : reflectRoots w=w) (eqs : RealRootEquations r w)
    (pos : ∀ x,0<derivativeFirst r w x ∧ 0<derivativeSecond r w x) (k : ℕ) (θ : ℝ) :
    let a := r^(k+1)
    let E := (4/3)*(2*((k:ℝ)+1)*π/(3*m))
    |moment (3*m) w.1 k θ-firstMode a*cos θ|≤E ∧
      |moment (3*m) w.2 k θ-secondMode a*cos θ|≤E := by
  have mpos : 0<(m:ℝ) := by exact_mod_cast hm
  have width : 0<π/(3*(m:ℝ)) := by positivity
  let L := -(π/2)
  have right : L+π=π/2 := by dsimp [L]; ring
  have H {d : ℕ} (F ρ : ℝ → ℝ) (q : Fin d → ℝ) (der : ∀ t,HasDerivAt F (ρ t) t)
      (positive : ∀ x,0<ρ x) (con : Continuous ρ) (volume : F (π/2)=F L+(d:ℝ)*(π/(3*m)))
      (lab : ∀ i,F (q i)=F L+((i.val:ℝ)+1/2)*(π/(3*m))) :
      |moment (3*m) q k θ-momentIntegral ρ L k θ|≤2*((k:ℝ)+1)*π/(3*m) := by
    have mono := strictMono_of_deriv_pos (fun t => (der t).deriv.symm ▸ positive t)
    have A := counting_quadrature width (by positivity : 0≤2*((k:ℝ)+1)) F ρ (testWave (k+1) θ)
      der mono con (by fun_prop [testWave]) (fun t _ => (positive t).le) volume q lab
      (fun t _ u _ => wave_lipschitz k θ t u)
    rw [moment,momentIntegral,right,abs_sub_comm]
    have e (b c : ℝ) : b/π-c/(3*m)=(b-π/(3*m)*c)/π := by field_simp [pi_ne_zero,mpos.ne']
    rw [e,abs_div,abs_of_pos pi_pos]
    apply (div_le_div_of_nonneg_right A pi_pos.le).trans_eq
    dsimp only [L]
    field_simp [pi_ne_zero,mpos.ne']; ring
  have ends := counts_endpoints hm r symm
  have labs := counts_labels hm symm eqs
  have conn := counting_continuous hr h1 w
  have A := H (countFirst r w) (derivativeFirst r w) w.1 (fun t => (count_derivatives hm hr h1 w t).1)
    (fun x => (pos x).1) conn.1 (by dsimp only [L]; rw [ends.1,ends.2.1]; push_cast; field_simp [mpos.ne']; ring) labs.1
  have B := H (countSecond r w) (derivativeSecond r w) w.2 (fun t => (count_derivatives hm hr h1 w t).2)
    (fun x => (pos x).2) conn.2 (by dsimp only [L]; rw [ends.2.2.1,ends.2.2.2]; field_simp [mpos.ne']; ring) labs.2
  obtain ⟨first,second⟩ := derivative_moments hr h1 w L k θ
  rw [first] at A
  rw [second] at B
  dsimp only
  apply mode_stability (pow_nonneg hr (k+1))
  · convert A using 2
    linear_combination -(cos θ)*(mode_equations (r^(k+1))).1
  · convert B using 2
    linear_combination -(cos θ)*(mode_equations (r^(k+1))).2

end Baxter.XYZ.Honeycomb.Bethe
