/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootSeparation
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.List.FinRange

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

/-- The principal sixth root gives a common choice for the multiplicative
rapidities. All physical weights depend on its sixth power after the gauge. -/
def physicalRapidity (ρ t : ℝ) := ((ρ:ℂ)*circleValue t)^((6:ℂ)⁻¹)

theorem physicalRapidity_six (ρ t : ℝ) : (physicalRapidity ρ t)^6=(ρ:ℂ)*circleValue t :=
  Complex.cpow_nat_inv_pow _ (by decide : 6≠0)

theorem physicalRapidity_radius {ρ : ℝ} (hρ : 0≤ρ) (t : ℝ) : ‖(physicalRapidity ρ t)^6‖=ρ := by
  rw [physicalRapidity_six,norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ]
  simp [circleValue,Complex.norm_exp,Complex.mul_re]

theorem physicalRapidity_ne_zero {ρ : ℝ} (hρ : 0<ρ) (t : ℝ) : physicalRapidity ρ t≠0 := by
  intro h
  have eq := physicalRapidity_radius hρ.le t
  simp [h] at eq
  linarith

def outerRapidities {m : ℕ} (r : ℝ) (w : Roots m) := List.ofFn fun i => physicalRapidity r (w.1 i)
def innerRapidities {m : ℕ} (r : ℝ) (w : Roots m) := List.ofFn fun i => physicalRapidity (r^2) (w.2 i)

theorem outerRapidities_mem {m : ℕ} (r : ℝ) (w : Roots m) (z : ℂ) :
    z∈outerRapidities r w ↔ ∃ i,z=physicalRapidity r (w.1 i) := by
  simp [outerRapidities,List.mem_ofFn,eq_comm]

theorem innerRapidities_mem {m : ℕ} (r : ℝ) (w : Roots m) (z : ℂ) :
    z∈innerRapidities r w ↔ ∃ i,z=physicalRapidity (r^2) (w.2 i) := by
  simp [innerRapidities,List.mem_ofFn,eq_comm]

theorem lifted_rapidities_simple {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0<r) (h1 : r<1)
    {w : Roots m} (symm : reflectRoots w=w) (eq : RealRootEquations r w) :
    (outerRapidities r w++innerRapidities r w).Nodup := by
  have sep := equations_circle_injective hm symm eq
  have inject {d : ℕ} {t : Fin d → ℝ} {ρ : ℝ} (hρ : 0<ρ)
      (H : Function.Injective (circleValue ∘ t)) : Function.Injective (fun i => physicalRapidity ρ (t i)) := by
    intro i j h
    have e := congrArg (fun a : ℂ => a^6) h
    simp only [physicalRapidity_six] at e
    exact H (mul_left_cancel₀ (show (ρ:ℂ)≠0 by exact_mod_cast hρ.ne') e)
  apply List.nodup_append'.mpr
  refine ⟨List.nodup_ofFn.mpr (inject hr sep.1),List.nodup_ofFn.mpr (inject (sq_pos_of_pos hr) sep.2),?_⟩
  intro v hv hi
  obtain ⟨i,iv⟩ := (outerRapidities_mem r w v).mp hv
  obtain ⟨j,jv⟩ := (innerRapidities_mem r w v).mp hi
  have e := congrArg (fun a : ℂ => ‖a^6‖) (iv.symm.trans jv)
  rw [physicalRapidity_radius hr.le,physicalRapidity_radius (sq_nonneg r)] at e
  nlinarith [mul_pos hr (sub_pos.mpr h1)]

end Baxter.XYZ.Honeycomb.Bethe

