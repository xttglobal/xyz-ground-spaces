/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheExchange

/-! Scalar scattering functions for the nested two-colour row. They
are given by cleared multiplicative rapidities to make their poles explicit. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def forwardF (s u v : K) := (v^6-s^6*u^6)/(s^3*(v^6-u^6))
def backwardF (s u v : K) := forwardF s v u
def forwardG (s u v : K) := ((1-s^6)*v^2*u^4)/(s^3*(v^6-u^6))
def backwardG (s u v : K) := -forwardG s u v

theorem forwardF_ratio (s u v : K) (hs : s≠0) (hu : u≠0) (hne : v^6≠u^6) :
    forwardF s u v=equalWeight s (v/u)/distinctWeight s (v/u) := by
  unfold forwardF equalWeight distinctWeight
  have e : (v/u)^6-1≠0 := by
    intro h; apply hne
    rw [div_pow,sub_eq_zero,div_eq_iff (pow_ne_zero _ hu),one_mul] at h
    exact h
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hs) (sub_ne_zero.mpr hne)) (mul_ne_zero (pow_ne_zero _ hs) e)]
  field_simp

theorem forwardG_ratio (s u v : K) (hs : s≠0) (hu : u≠0) (hne : v^6≠u^6) :
    forwardG s u v=exchange s (v/u) 1 2/distinctWeight s (v/u) := by
  unfold forwardG distinctWeight
  have e : (v/u)^6-1≠0 := by
    intro h; apply hne
    rw [div_pow,sub_eq_zero,div_eq_iff (pow_ne_zero _ hu),one_mul] at h
    exact h
  rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hs) (sub_ne_zero.mpr hne)) (mul_ne_zero (pow_ne_zero _ hs) e)]
  simp (config := {decide := true}) only [exchange,ite_true,if_false]
  field_simp

theorem backwardG_ratio (s u v : K) (hs : s≠0) (hv : v≠0) (hne : v^6≠u^6) :
    backwardG s u v=exchange s (u/v) 2 1/distinctWeight s (u/v) := by
  have e : (u/v)^6-1≠0 := by
    intro h; apply hne.symm
    rw [div_pow,sub_eq_zero,div_eq_iff (pow_ne_zero _ hv),one_mul] at h
    exact h
  unfold backwardG forwardG distinctWeight
  rw [←neg_div,div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hs) (sub_ne_zero.mpr hne)) (mul_ne_zero (pow_ne_zero _ hs) e)]
  simp (config := {decide := true}) only [exchange,if_false]
  field_simp
  ring

theorem forward_partial_fraction (s u v w : K) (hs : s≠0) (uv : u^6≠v^6) (uw : u^6≠w^6) (vw : v^6≠w^6) :
    forwardF s u v*forwardG s u w-forwardG s u v*forwardG s v w=forwardG s u w*forwardF s w v := by
  unfold forwardF forwardG
  field_simp [sub_ne_zero.mpr uv.symm,sub_ne_zero.mpr uw.symm,sub_ne_zero.mpr vw,sub_ne_zero.mpr vw.symm]
  ring

theorem backward_partial_fraction (s u v w : K) (hs : s≠0) (uv : u^6≠v^6) (uw : u^6≠w^6) (vw : v^6≠w^6) :
    backwardF s u v*backwardG s u w-backwardG s u v*backwardG s v w=backwardG s u w*backwardF s w v := by
  unfold backwardF backwardG forwardF forwardG
  field_simp [sub_ne_zero.mpr uv,sub_ne_zero.mpr uv.symm,sub_ne_zero.mpr uw.symm,sub_ne_zero.mpr vw,sub_ne_zero.mpr vw.symm]
  ring

end Baxter.XYZ.Honeycomb.Bethe
