/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheRootDomain
import Baxter.XYZColourBethePeriodic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! Continuity of a physical transfer entry and avoidance of the
finitely many exceptional external spectral parameters. -/
noncomputable section
open Filter Topology
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem avoid_sixth (a : ℂ) : ∀ᶠ u : ℂ in cofinite,u^6≠a := by
  have h := (Polynomial.finite_setOf_isRoot (Polynomial.X_pow_sub_C_ne_zero (n:=6) (by decide) a)).compl_mem_cofinite
  filter_upwards [h] with u hu
  simpa only [Polynomial.IsRoot.def,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_C,Set.mem_compl_iff,Set.mem_setOf_eq,sub_eq_zero] using hu

theorem generic_external (s : ℂ) (vs ws : List ℂ) (hs : s≠0) :
    ∀ᶠ u : ℂ in cofinite,ExternalRegular s u vs ws := by
  have finite (zs : List ℂ) : ∀ᶠ u : ℂ in cofinite,∀ v∈zs,u^6≠v^6 ∧ u^6≠s^6*v^6 ∧ v^6≠s^6*u^6 := by
    induction zs with
    | nil => simp
    | cons v zs ih =>
      filter_upwards [ih,avoid_sixth (v^6),avoid_sixth (s^6*v^6),avoid_sixth (v^6/s^6)] with u tail e f g
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · refine ⟨e,f,fun eq => g ((eq_div_iff (pow_ne_zero _ hs)).mpr ?_)⟩
        simpa only [mul_comm] using eq.symm
      · exact tail z hz
  filter_upwards [finite (vs++ws),avoid_sixth 0,avoid_sixth 1,avoid_sixth (s^6)] with u labels nz unit anis
  exact ⟨fun e => nz (by simp [e]),unit,anis,fun v hv => labels v (List.mem_append.mpr hv)⟩

private theorem spectral_sweep (s : ℂ) (a : Fin 3) (xs : List (Fin 3)) (F : Fin 3 → Wave ℂ) :
    Continuous (fun t => sweep s t a xs F) := by
  induction xs generalizing a F with
  | nil => exact continuous_const
  | cons i xs ih =>
    simp only [sweep,applyVertex]
    have l : Continuous (fun t : ℂ => straight s t a i) := by unfold straight; split <;> fun_prop
    have r : Continuous (fun t : ℂ => exchange s t a i) := by unfold exchange; split_ifs <;> fun_prop
    exact (l.mul (ih a _)).add (r.mul (ih i _))

theorem spectral_transfer (s : ℂ) (H : Wave ℂ) (ds : List (Fin 3)) :
    Continuous (fun t => transferOp s t H ds) := by
  simp only [transferOp,LinearMap.sum_apply,Finset.sum_apply]
  apply continuous_finsetSum
  intro a _
  exact spectral_sweep s a ds _

theorem list_product_at (F : ℂ → ℂ → ℂ) (vs : List ℂ) (t : ℂ)
    (cont : ∀ v∈vs,ContinuousAt (fun u => F u v) t) : ContinuousAt (fun u => (vs.map (F u)).prod) t := by
  induction vs with
  | nil => exact continuousAt_const
  | cons v vs ih => exact (cont v List.mem_cons_self).mul (ih (fun w hw => cont w (List.mem_cons_of_mem _ hw)))

end Baxter.XYZ.Honeycomb.Bethe
