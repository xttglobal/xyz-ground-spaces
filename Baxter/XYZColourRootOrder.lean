/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootContinuity
import Baxter.XYZColourRootEquations
import Mathlib.Topology.Order.IntermediateValue

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem indexAngle_strict {m : ℕ} : StrictMono (@indexAngle m) := by
  intro i j hij
  have h : (i.val:ℝ)<j.val := by exact_mod_cast hij
  unfold indexAngle
  exact mul_lt_mul_of_pos_left (by linarith) (by positivity)

theorem center_strict {m : ℕ} : StrictMono (@center m) := by
  intro i j hij
  have h : (i.val:ℝ)<j.val := by exact_mod_cast hij
  have mpos : 0<(m:ℝ) := by exact_mod_cast i.pos
  unfold center
  apply div_lt_div_of_pos_right _ mpos
  exact mul_lt_mul_of_pos_left (by linarith) pi_pos

theorem equations_injective {m : ℕ} {r : ℝ} {w : Roots m} (H : RealRootEquations r w) :
    Function.Injective w.1 ∧ Function.Injective w.2 := by
  refine ⟨?_,?_⟩
  · intro i j h
    apply indexAngle_strict.injective
    rw [←H.1 i,←H.1 j,h]
  · intro i j h
    apply indexAngle_strict.injective
    rw [←H.2 i,←H.2 j,h]

theorem phase_period (r t : ℝ) : rootPhase r (t+π)=rootPhase r t+2*π := by
  have e (j : ℕ) : phaseTerm r (t+π) j=phaseTerm r t j := by
    unfold phaseTerm
    rw [show 2*((j:ℝ)+1)*(t+π)=2*((j:ℝ)+1)*t+((j+1:ℕ):ℝ)*(2*π) from by push_cast; ring,
      sin_add_nat_mul_two_pi]
  unfold rootPhase phaseCorrection
  simp_rw [e]
  ring

theorem branch_sorted {A : Type*} [TopologicalSpace A] [PreconnectedSpace A] {m : ℕ}
    (r : A → ℝ) (w : A → Roots m) (hw : Continuous w) (a : A) (start : w a=(center,center))
    (eqs : ∀ p,RealRootEquations (r p) (w p)) (p : A) : StrictMono (w p).1 ∧ StrictMono (w p).2 := by
  have go {d : ℕ} (g : A → Fin d → ℝ) (hg : Continuous g) (beginning : g a=center)
      (inj : ∀ u,Function.Injective (g u)) : StrictMono (g p) := by
    intro i j hij
    have init : g a i<g a j := beginning ▸ center_strict hij
    by_contra! fail
    obtain ⟨u,hu⟩ := intermediate_value_univ₂ ((continuous_apply i).comp hg) ((continuous_apply j).comp hg)
      init.le fail
    exact hij.ne (inj u hu)
  exact ⟨go _ hw.fst (congrArg Prod.fst start) (fun u => (equations_injective (eqs u)).1),
    go _ hw.snd (congrArg Prod.snd start) (fun u => (equations_injective (eqs u)).2)⟩

theorem crystalBranch_sorted {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (hb : r≤1/17) :
    StrictMono (crystalBranch hm hr hb).1 ∧ StrictMono (crystalBranch hm hr hb).2 := by
  letI : PreconnectedSpace SmallDeformation := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact branch_sorted (fun p : SmallDeformation => p.val) (fun p => crystalBranch hm p.property.1 p.property.2)
    (crystalBranch_continuous hm) ⟨0,by norm_num⟩ (crystalBranch_zero hm)
    (fun p => crystalBranch_equations hm p.property.1 p.property.2) ⟨r,hr,hb⟩

end Baxter.XYZ.Honeycomb.Bethe
