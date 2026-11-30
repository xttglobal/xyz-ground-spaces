/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCountingFunctions
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
open Filter
open scoped Topology ContDiff
namespace Baxter.XYZ.Honeycomb.Bethe

/-- The finite-dimensional logarithmic equations scaled by twice the strip
width. Its derivative in the root variables is the normalized Gaudin map. -/
def rootResidual {m : ℕ} (r : ℝ) (w : Roots m) : Roots m :=
  (fun i => countFirst r w (w.1 i)-indexAngle i/(6*m),
   fun i => countSecond r w (w.2 i)-indexAngle i/(6*m))

theorem zero_rootResidual_iff {m : ℕ} (hm : 0<m) (r : ℝ) (w : Roots m) :
    rootResidual r w=0 ↔ RealRootEquations r w := by
  have den : (6*(m:ℝ))≠0 := by positivity
  constructor
  · intro eq
    constructor
    · intro i
      have h := congrArg (fun p : Roots m => p.1 i) eq
      change _/(6*(m:ℝ))-indexAngle i/(6*m)=0 at h
      exact (div_left_inj' den).mp (sub_eq_zero.mp h)
    · intro i
      have h := congrArg (fun p : Roots m => p.2 i) eq
      change _/(6*(m:ℝ))-indexAngle i/(6*m)=0 at h
      exact (div_left_inj' den).mp (sub_eq_zero.mp h)
  · intro h
    apply Prod.ext <;> funext i
    · change _/(6*(m:ℝ))-indexAngle i/(6*m)=0
      rw [h.1,sub_self]
    · change _/(6*(m:ℝ))-indexAngle i/(6*m)=0
      rw [h.2,sub_self]

/-- A continuous curve on an analytic level set agrees locally with the
analytic implicit function whenever the root Jacobian is invertible. -/
theorem analytic_implicit_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℝ × E → E) (w : ℝ → E) (t : ℝ) (cont : ContinuousAt w t)
    (regular : AnalyticAt ℝ F (t,w t))
    (inv : (fderiv ℝ F (t,w t) ∘L ContinuousLinearMap.inr ℝ ℝ E).IsInvertible)
    (eq : ∀ᶠ s in 𝓝 t,F (s,w s)=F (t,w t)) : AnalyticAt ℝ w t := by
  have hf : ContDiffAt ℝ ω F (t,w t) := regular.contDiffAt
  have pos : (ω : WithTop ℕ∞)≠0 := by simp
  have graph : Tendsto (fun s => (s,w s)) (𝓝 t) (𝓝 (t,w t)) := continuousAt_id.prodMk cont
  apply (hf.contDiffAt_implicitFunction pos inv).analyticAt.congr
  filter_upwards [graph.eventually (hf.eventually_apply_eq_iff_implicitFunction pos inv),eq] with s he hs
  exact he.mp hs

end Baxter.XYZ.Honeycomb.Bethe

