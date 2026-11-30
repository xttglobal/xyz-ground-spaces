/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheExchange

/-! Scalar separation and nonvanishing conditions on two finite Bethe root lists. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

def rootLabels (vs ws : List K) : Set K := {z | z∈vs ∨ z∈ws}

structure RootRegular (s : K) (vs ws : List K) : Prop where
  deformation : s≠0
  anisotropy : 1-s^6≠0
  simple : (vs++ws).Nodup
  nonzero : ∀ z∈rootLabels vs ws,z≠0
  powers : Set.InjOn (fun z : K => z^6) (rootLabels vs ws)
  exchange : ∀ v∈rootLabels vs ws,∀ w∈rootLabels vs ws,v≠w → equalWeight s (v/w)≠0
  outerEqual : ∀ z∈vs,equalWeight s z≠0
  outerDistinct : ∀ z∈vs,distinctWeight s z≠0

theorem ratio_injective {s : K} {S : Set K} (hs : s≠0) (h1 : 1-s^6≠0)
    (powInj : Set.InjOn (fun z : K => z^6) S) (non : ∀ z∈S,distinctWeight s z≠0) :
    Set.InjOn (fun z => equalWeight s z/distinctWeight s z) S := by
  intro v hv w hw eq
  have h := (div_eq_div_iff (non v hv) (non w hw)).mp eq
  unfold equalWeight distinctWeight at h
  have hz : s^3*(1-s^6)*(v^6-w^6)=0 := by linear_combination -h
  exact powInj hv hw (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (pow_ne_zero _ hs) h1)))

def ExternalRegular (s u : K) (vs ws : List K) : Prop :=
  u≠0 ∧ u^6≠1 ∧ u^6≠s^6 ∧ ∀ v∈rootLabels vs ws,u^6≠v^6 ∧ u^6≠s^6*v^6 ∧ v^6≠s^6*u^6

theorem crossing_nonzero {s z w : K} (hw : w≠0) (h : z^6≠s^6*w^6) : equalWeight s (z/w)≠0 := by
  unfold equalWeight
  rw [sub_ne_zero,ne_eq,div_pow,div_eq_iff (pow_ne_zero _ hw)]
  exact h

end Baxter.XYZ.Honeycomb.Bethe
