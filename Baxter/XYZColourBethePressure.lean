/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootSeparation
import Baxter.XYZColourRootModes
import Baxter.XYZColourCriticalPressure

noncomputable section
open Real Set Filter Matrix
open scoped Topology
namespace Baxter.XYZ.Honeycomb.Bethe

/-- The physical Fourier pressure at deformation s is the second-level
root-density moment with the difference of the two logarithmic kernels. -/
theorem root_density_pressure {s : ℝ} (hs : 0<s) (h1 : s<1) :
    (∑' k : ℕ,(1-((s^3)^(k+1))^2)*secondMode ((s^3)^(k+1))/((k:ℝ)+1))=
      2*massiveLogProduct (s^3)+log s := by
  have pressure := massive_pressure_series (pow_pos hs 3) (pow_lt_one₀ hs.le h1 (by decide : 3≠0))
  rw [Real.log_pow] at pressure
  have eq := tsum_congr (L:=SummationFilter.unconditional ℕ) (fun k : ℕ => show
      (1-((s^3)^(k+1))^2)*secondMode ((s^3)^(k+1))/((k:ℝ)+1)=
      ((s^3)^2)^(k+1)*(1-((s^3)^2)^(k+1))/(1+((s^3)^2)^(k+1)+(((s^3)^2)^(k+1))^2)/((k:ℝ)+1) by
    rw [pow_right_comm (s^3) 2 (k+1)]
    unfold secondMode modeDen
    rw [show ((s^3)^(k+1))^4=(((s^3)^(k+1))^2)^2 by ring]
    ring)
  rw [eq,←pressure]
  ring

/-- A continuous branch of reflected logarithmic solutions with its
finite balanced Bethe spectrum gives a positive physical strip vector
at the prescribed deformation. -/
theorem rootProduct_positive_strip {n : ℕ} [NeZero n] {S : ℝ} (hS : 0<S) (h1 : S<1)
    (w : Icc 0 (S^3) → Roots (2*n)) (cont : Continuous w)
    (initial : w ⟨0,le_rfl,(pow_pos hS 3).le⟩=(center,center))
    (symm : ∀ t,reflectRoots (w t)=w t) (eqs : ∀ t,RealRootEquations t.val (w t))
    (spec : ∀ (s : ℝ) (hs : 0<s) (hle : s≤S),
      (rootProduct (s^3) (w ⟨s^3,(pow_pos hs 3).le,pow_le_pow_left₀ hs.le hle 3⟩).2 : ℂ)∈
        spectrum ℂ ((crystalPopulation (3*(2*n)) (fun _ => 2*n) s).map Complex.ofReal)) :
    let q := rootProduct (S^3) (w ⟨S^3,(pow_pos hS 3).le,le_rfl⟩).2
    0<q ∧ HasPositiveStrip n S q := by
  let cube (t : Icc 0 S) : Icc 0 (S^3) :=
    ⟨t.val^3,pow_nonneg t.property.1 _,pow_le_pow_left₀ t.property.1 t.property.2 _⟩
  have cc : Continuous cube := (continuous_subtype_val.pow 3).subtype_mk _
  let v (t : Icc 0 S) := (w (cube t)).2
  have vc : Continuous v := cont.snd.comp cc
  have hn : 0<n := NeZero.pos _
  have reg (t : Icc 0 S) (i : Fin (2*n)) : circleValue (v t i)≠1 :=
    equations_rootProduct_regular hn (symm _) (eqs _) _
  let q (t : Icc 0 S) := rootProduct (t.val^3) (v t)
  have qc : Continuous q := continuous_rootProduct _ _ (continuous_subtype_val.pow 3)
    (fun i => (continuous_apply i).comp vc) reg
  have qp (t : Icc 0 S) : 0<q t := rootProduct_positive (pow_nonneg t.property.1 _)
    (pow_lt_one₀ t.property.1 (t.property.2.trans_lt h1) (by decide : 3≠0)) _ (reg t)
  let z : Icc 0 S := ⟨0,le_rfl,hS.le⟩
  have cz : cube z=⟨0,le_rfl,(pow_pos hS 3).le⟩ := Subtype.ext (by simp [z,cube])
  have qz : q z=1 := by
    dsimp only [q,v]
    rw [cz,initial]
    change rootProduct ((0:ℝ)^3) (center (m:=2*n))=1
    rw [zero_pow (by decide : 3≠0)]
    exact rootProduct_crystal (by omega) ⟨n,by omega⟩
  have pos := balanced_physical_branch (2*n) (by omega) hS h1.le q qc qp qz
    (fun t ht => spec t.val ht t.property.2)
  exact ⟨qp ⟨S,hS.le,le_rfl⟩,pos ⟨S,hS.le,le_rfl⟩ hS⟩

end Baxter.XYZ.Honeycomb.Bethe

