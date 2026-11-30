/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPhysicalBranch
import Baxter.XYZColourRootProduct
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
open Matrix Filter Set
open scoped Topology ContDiff
namespace Baxter.XYZ.Honeycomb

private theorem analytic_crystal_entry (x : ℕ) [NeZero x] (v w : BoundaryRow x) (t : ℝ) :
    AnalyticAt ℝ (fun s => crystalTransfer x s v w) t := by
  change AnalyticAt ℝ (fun s : ℝ => ∑ b : BoundaryRow x,∏ i,crystalVertex s (b i) (v i) (b (i+1)) (w i)) t
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_prod
  intro i _
  unfold crystalVertex
  split_ifs <;> fun_prop

private theorem real_det_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (q : ℝ) :
    (q:ℂ)∈spectrum ℂ (A.map Complex.ofReal) ↔ (Matrix.scalar I q-A).det=0 := by
  change Complex.ofRealHom q∈spectrum ℂ (A.map Complex.ofRealHom) ↔ _
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,Matrix.charpoly_map A Complex.ofRealHom,←Matrix.eval_charpoly]
  exact ⟨fun h => h.of_map Complex.ofReal_injective,fun h => (show A.charpoly.IsRoot q from h).map⟩

private theorem analytic_det_at {I : Type*} [Fintype I] [DecidableEq I] (A : ℝ → Matrix I I ℝ)
    {t : ℝ} (ha : ∀ i j,AnalyticAt ℝ (fun s => A s i j) t) :
    AnalyticAt ℝ (fun s => (A s).det) t := by
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply AnalyticAt.mul analyticAt_const
  exact Finset.analyticAt_fun_prod _ (fun _ _ => ha _ _)

/-- The determinant of the original balanced transfer continues a local
spectral identity through the whole connected analytic root branch. A single
interval of nonvanishing Bethe vectors therefore suffices. -/
theorem analytic_balanced_spectrum (k : ℕ) [NeZero (3*k)] {U : Set ℝ} (hU : IsPreconnected U)
    (q : ℝ → ℝ) (hq : AnalyticOnNhd ℝ q U) {t : ℝ} (ht : t∈U)
    (seed : ∀ᶠ s in 𝓝 t,(q s:ℂ)∈spectrum ℂ ((crystalPopulation (3*k) (fun _ => k) s).map Complex.ofReal)) :
    ∀ s∈U,(q s:ℂ)∈spectrum ℂ ((crystalPopulation (3*k) (fun _ => k) s).map Complex.ofReal) := by
  let A (s : ℝ) := crystalPopulation (3*k) (fun _ => k) s
  let f (s : ℝ) := (Matrix.scalar _ (q s)-A s).det
  have analytic : AnalyticOnNhd ℝ f U := by
    intro u hu
    apply analytic_det_at
    intro i j
    apply AnalyticAt.sub _ (analytic_crystal_entry _ i.val j.val u)
    simp only [Matrix.scalar_apply,Matrix.diagonal_apply]
    split_ifs
    · exact hq u hu
    · exact analyticAt_const
  have init : f =ᶠ[𝓝 t] 0 := seed.mono fun s h => (real_det_spectrum (A s) (q s)).mp h
  have all := analytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU ht init
  exact fun s hs => (real_det_spectrum (A s) (q s)).mpr (all hs)

namespace Bethe

/-- Away from its poles the scalar root product is real analytic
in the deformation and in the ordered root coordinates. -/
theorem analytic_rootProduct_at {m : ℕ} (r : ℝ → ℝ) (v : ℝ → Fin m → ℝ)
    {t : ℝ} (hr : AnalyticAt ℝ r t) (hv : ∀ i,AnalyticAt ℝ (fun s => v s i) t)
    (h0 : 0≤r t) (h1 : r t<1) (regular : ∀ i,circleValue (v t i)≠1) :
    AnalyticAt ℝ (fun s => rootProduct (r s) (v s)) t := by
  unfold rootProduct
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_fun_prod
  intro i _
  have circ : AnalyticAt ℝ (fun s => circleValue (v s i)) t := by
    unfold circleValue
    apply analyticAt_cexp.restrictScalars.comp
    exact (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp (hv i))).mul analyticAt_const
  have cn : ‖circleValue (v t i)‖=1 := by simp [circleValue,Complex.norm_exp,Complex.mul_re]
  have sm : ‖(r t:ℂ)^2*circleValue (v t i)‖<1 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h0,cn,mul_one]
    exact pow_lt_one₀ h0 h1 (by decide)
  have a : 1-(r t:ℂ)^2*circleValue (v t i)≠0 := by
    intro e; rw [←sub_eq_zero.mp e,norm_one] at sm; exact lt_irrefl _ sm
  have b : 1-circleValue (v t i)≠0 := sub_ne_zero.mpr (regular i).symm
  have ac := (Complex.ofRealCLM.analyticAt _).comp hr
  have nm (f : ℝ → ℂ) (h : AnalyticAt ℝ f t) (hn : f t≠0) : AnalyticAt ℝ (fun s => ‖f s‖) t :=
    ((h.contDiffAt (n:=ω)).norm ℝ hn).analyticAt
  have num := nm (fun u => 1-(r u:ℂ)^2*circleValue (v u i)) (analyticAt_const.sub ((ac.pow 2).mul circ)) a
  have den := nm (fun u => 1-circleValue (v u i)) (analyticAt_const.sub circ) b
  exact num.div den (norm_ne_zero_iff.mpr b)

end Bethe
end Baxter.XYZ.Honeycomb

