/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootEquations
import Baxter.XYZColourRootKernel

/-! The physical counting functions and their derivatives before
any passage to empirical densities or to the thermodynamic limit. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def countFirst {m : ℕ} (r : ℝ) (w : Roots m) (t : ℝ) :=
  (3*(m:ℝ)*rootPhase r t-(∑ i,rootPhase (r^2) (t-w.1 i))+(∑ i,rootPhase r (t-w.2 i)))/(6*m)

def countSecond {m : ℕ} (r : ℝ) (w : Roots m) (t : ℝ) :=
  ((∑ i,rootPhase r (t-w.1 i))-(∑ i,rootPhase (r^2) (t-w.2 i)))/(6*m)

def derivativeFirst {m : ℕ} (r : ℝ) (w : Roots m) (t : ℝ) :=
  phaseKernel r t-(∑ i,phaseKernel (r^2) (t-w.1 i))/(3*m)+(∑ i,phaseKernel r (t-w.2 i))/(3*m)

def derivativeSecond {m : ℕ} (r : ℝ) (w : Roots m) (t : ℝ) :=
  (∑ i,phaseKernel r (t-w.1 i))/(3*m)-(∑ i,phaseKernel (r^2) (t-w.2 i))/(3*m)

theorem count_derivatives {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1) (w : Roots m) (t : ℝ) :
    HasDerivAt (countFirst r w) (derivativeFirst r w t) t ∧ HasDerivAt (countSecond r w) (derivativeSecond r w t) t := by
  have row {n} (q : Fin n → ℝ) {s : ℝ} (hs : 0≤s) (hs1 : s<1) :
      HasDerivAt (fun y => ∑ i,rootPhase s (y-q i)) (2*∑ i,phaseKernel s (t-q i)) t := by
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [mul_one,Function.comp_def,id_eq] using ((rootPhase_derivative hs hs1 (t-q i)).comp t ((hasDerivAt_id t).sub_const (q i)))
  have sq : r^2<1 := pow_lt_one₀ hr h1 (by decide)
  have den : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  constructor
  · have H := ((((rootPhase_derivative hr h1 t).const_mul (3*(m:ℝ))).sub (row w.1 (sq_nonneg r) sq)).add
        (row w.2 hr h1)).div_const (6*(m:ℝ))
    have eq : derivativeFirst r w t=((3*(m:ℝ))*(2*phaseKernel r t)-2*∑ i,phaseKernel (r^2) (t-w.1 i)+
        2*∑ i,phaseKernel r (t-w.2 i))/(6*m) := by
      unfold derivativeFirst; field_simp; ring
    rw [eq]; exact H
  · have H := ((row w.1 hr h1).sub (row w.2 (sq_nonneg r) sq)).div_const (6*(m:ℝ))
    have eq : derivativeSecond r w t=((2*∑ i,phaseKernel r (t-w.1 i))-2*∑ i,phaseKernel (r^2) (t-w.2 i))/(6*m) := by
      unfold derivativeSecond; field_simp; ring
    rw [eq]; exact H

private theorem summed_odd {n : ℕ} (r : ℝ) (q : Fin n → ℝ) (hq : ∀ i,-q i.rev=q i) (t : ℝ) :
    (∑ i,rootPhase r (-t-q i))= -(∑ i,rootPhase r (t-q i)) := by
  rw [←Equiv.sum_comp Fin.revPerm (fun i => rootPhase r (-t-q i))]
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change rootPhase r (-t-q i.rev)= -rootPhase r (t-q i)
  rw [show -t-q i.rev= -(t-q i) from by linarith [hq i]]
  simp only [rootPhase,phase_odd]; ring

theorem counts_odd {m : ℕ} {w : Roots m} (hw : reflectRoots w=w) (r t : ℝ) :
    countFirst r w (-t)= -countFirst r w t ∧ countSecond r w (-t)= -countSecond r w t := by
  have h0 i := congrArg (fun q : Roots m => q.1 i) hw
  have h1 i := congrArg (fun q : Roots m => q.2 i) hw
  unfold countFirst countSecond
  rw [summed_odd (r^2) w.1 h0 t,summed_odd r w.2 h1 t,summed_odd r w.1 h0 t,summed_odd (r^2) w.2 h1 t]
  simp only [rootPhase,phase_odd]
  constructor <;> ring

end Baxter.XYZ.Honeycomb.Bethe
