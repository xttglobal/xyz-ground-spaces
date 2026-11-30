/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRapidities
import Baxter.XYZColourBetheRegularRoots

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

theorem physical_roots_regular {m : ℕ} (hm : 0<m) {s : ℝ} (hs : 0<s) (hs1 : s<1)
    {w : Roots m} (symm : reflectRoots w=w) (eq : RealRootEquations (s^3) w) :
    RootRegular (s:ℂ) (outerRapidities (s^3) w) (innerRapidities (s^3) w) := by
  let r := s^3
  have hr : 0<r := pow_pos hs _
  have h1 : r<1 := pow_lt_one₀ hs.le hs1 (by decide)
  have r2 : r^2<r := by nlinarith [mul_pos hr (sub_pos.mpr h1)]
  have s6 : (s:ℂ)^6=(r:ℂ)^2 := by dsimp [r]; push_cast; ring
  let S := rootLabels (outerRapidities r w) (innerRapidities r w)
  have radius {a : ℂ} (ha : a∈S) : ‖a^6‖=r ∨ ‖a^6‖=r^2 := by
    rcases ha with h|h
    · obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp h
      exact Or.inl (physicalRapidity_radius hr.le _)
    · obtain ⟨i,rfl⟩ := (innerRapidities_mem _ _ _).mp h
      exact Or.inr (physicalRapidity_radius (sq_nonneg r) _)
  have nz {a : ℂ} (ha : a∈S) : a≠0 := by
    intro h
    have H := radius ha
    rw [h,zero_pow (by decide : 6≠0),norm_zero] at H
    rcases H with h|h <;> nlinarith [sq_pos_of_pos hr]
  have recov {a : ℂ} (ha : a∈S) : a=(a^6)^((6:ℂ)⁻¹) := by
    rcases ha with h|h
    · obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp h
      rw [physicalRapidity_six]; rfl
    · obtain ⟨i,rfl⟩ := (innerRapidities_mem _ _ _).mp h
      rw [physicalRapidity_six]; rfl
  have ns6 : ‖(s:ℂ)^6‖=r^2 := by rw [s6,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr.le]
  have snz : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  refine ⟨snz,?_,lifted_rapidities_simple hm hr h1 symm eq,fun a ha => nz ha,?_,?_,?_,?_⟩
  · intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,ns6] at e
    linarith
  · intro a ha b hb H
    exact (recov ha).trans ((congrArg (fun y : ℂ => y^((6:ℂ)⁻¹)) H).trans (recov hb).symm)
  · intro a ha b hb _
    rw [equalWeight,sub_ne_zero,div_pow]
    intro H
    have val := congrArg norm ((div_eq_iff (pow_ne_zero _ (nz hb))).mp H)
    rw [norm_mul,ns6] at val
    have up : ‖b^6‖<1 := (radius hb).elim (fun h => h ▸ h1) (fun h => h ▸ r2.trans h1)
    have low : r^2≤‖a^6‖ := (radius ha).elim (fun h => h ▸ r2.le) (fun h => h ▸ le_rfl)
    nlinarith [mul_pos (sq_pos_of_pos hr) (sub_pos.mpr up)]
  · intro a ha H
    obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp ha
    have e := congrArg norm (sub_eq_zero.mp H)
    rw [physicalRapidity_radius hr.le,ns6] at e
    linarith
  · intro a ha
    obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp ha
    apply mul_ne_zero (pow_ne_zero _ snz) (sub_ne_zero.mpr _)
    intro H
    have e := congrArg norm H
    rw [physicalRapidity_radius hr.le,norm_one] at e
    linarith

theorem physical_rapidity_poles {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) (hs1 : s<1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eq : RealRootEquations (s^3) w) :
    (∀ v∈outerRapidities (s^3) w,(s:ℂ)^6≠v^6) ∧
      (∀ v∈innerRapidities (s^3) w,(s:ℂ)^6≠v^6) := by
  let r := s^3
  have hr : 0<r := pow_pos hs _
  have h1 : r<1 := pow_lt_one₀ hs.le hs1 (by decide)
  have s6 : (s:ℂ)^6=((r^2:ℝ):ℂ) := by dsimp [r]; push_cast; ring
  constructor
  · intro v hv H
    obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp hv
    have e := congrArg norm H
    rw [physicalRapidity_radius hr.le,s6,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg r)] at e
    nlinarith [mul_pos hr (sub_pos.mpr h1)]
  · intro v hv H
    obtain ⟨i,rfl⟩ := (innerRapidities_mem _ _ _).mp hv
    rw [physicalRapidity_six,s6] at H
    exact equations_rootProduct_regular hn symm eq i ((mul_right_eq_self₀.mp H.symm).resolve_right
      (by exact_mod_cast (sq_pos_of_pos hr).ne'))

end Baxter.XYZ.Honeycomb.Bethe

