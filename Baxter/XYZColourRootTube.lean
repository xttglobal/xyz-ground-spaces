/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootBootstrap
import Baxter.XYZColourRootGaudinUniform
import Baxter.XYZColourRootAnalytic
import Mathlib.Algebra.Order.ToIntervalMod

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real Set

theorem density_periodic (b : Bool) (r : ℝ) : Function.Periodic (density b r) π := by
  intro x
  have e (j : ℕ) : cos (2*((j:ℝ)+1)*(x+π))=cos (2*((j:ℝ)+1)*x) := by
    rw [show 2*((j:ℝ)+1)*(x+π)=2*((j:ℝ)+1)*x+((j+1:ℕ):ℝ)*(2*π) from by push_cast; ring,
      cos_add_nat_mul_two_pi]
  simp only [density,cosineDensity,e]

theorem density_lower_all {R : ℝ} (hR : 0≤R) (h1 : R<1) :
    ∃ c : ℝ,0<c ∧ ∀ r∈Icc 0 R,∀ t b,c≤density b r t := by
  obtain ⟨c,hc,H⟩ := density_uniform_lower hR h1
  refine ⟨c,hc,?_⟩
  intro r hr t b
  let x := toIcoMod pi_pos (-(π/2)) t
  have hx := toIcoMod_mem_Ico pi_pos (-(π/2)) t
  have bd : x∈Icc (-(π/2)) (π/2) := ⟨hx.1,by linarith [hx.2]⟩
  obtain ⟨k,ht⟩ := ((toIcoMod_eq_iff pi_pos).mp (rfl : toIcoMod pi_pos (-(π/2)) t=x)).2
  rw [ht,(density_periodic b r).zsmul k x]
  exact H r hr x bd b

theorem large_width_root_tube {R : ℝ} (hR0 : 0≤R) (hR : R<1) :
    ∃ c : ℝ,0<c ∧ c≤1/12 ∧ ∃ n₀ : ℕ,∀ m≥n₀,0<m → ∀ r∈Icc 0 R,∀ w : Roots m,
      reflectRoots w=w → RealRootEquations r w → (∀ x,c≤derivativeFirst r w x ∧ c≤derivativeSecond r w x) →
      ((∀ x,2*c≤derivativeFirst r w x ∧ 2*c≤derivativeSecond r w x) ∧ (fderiv ℝ (rootResidual r) w).IsInvertible) := by
  obtain ⟨l,hl,lower⟩ := density_lower_all hR0 hR
  let c := min (l/4) (1/12)
  have hc : 0<c := lt_min (by positivity) (by norm_num)
  have cl : 4*c≤l := by dsimp [c]; linarith [min_le_left (l/4) (1/12:ℝ)]
  let D := 32*π*R/(1-R)^2
  have DP : 0≤D := by dsimp [D]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (D/c)
  obtain ⟨k,hk⟩ := large_gaudin_invertible hR0 hR hc
  refine ⟨c,hc,min_le_right _ _,max n k,?_⟩
  intro m bound hm r hr w symm eqs lo
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have nm : (n:ℝ)≤m := by exact_mod_cast (le_max_left n k).trans bound
  have err : D/(9*m)≤c := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [(div_lt_iff₀ hc).mp (hn.trans_le nm),mul_pos hc mp]
  constructor
  · intro t
    have H := derivative_density_error hm hr.1 hr.2 hR symm eqs (fun x => ⟨hc.trans_le (lo x).1,hc.trans_le (lo x).2⟩) t
    exact ⟨by linarith [(abs_le.mp (H.1.trans err)).1,lower r hr t false],
      by linarith [(abs_le.mp (H.2.trans err)).1,lower r hr t true]⟩
  · apply hk m ((le_max_right n k).trans bound) hm r hr.1 hr.2 w symm eqs lo
    exact ((rootResidual_analytic_abs r w (by rw [abs_of_nonneg hr.1]; exact hr.2.trans_lt hR)).differentiableAt.hasFDerivAt.comp w
      (hasFDerivAt_prodMk_right r w)).differentiableAt

end Baxter.XYZ.Honeycomb.Bethe
