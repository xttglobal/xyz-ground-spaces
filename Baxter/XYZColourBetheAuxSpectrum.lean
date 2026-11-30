/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourBetheNestedSites
import Baxter.XYZColourBetheNestedEigen

/-! The two evaluations of the nested row entering the first-level
action. At an occupied spectral site the full polynomial R is a swap. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
variable {K : Type*} [Field K]

theorem vacuumFactor_nonzero (s t : K) (vs : List K) (h : ∀ v∈vs,distinctWeight s (t/v)≠0) :
    vacuumFactor distinctWeight s t vs≠0 := by
  induction vs with
  | nil => exact one_ne_zero
  | cons v vs ih => exact mul_ne_zero (h v List.mem_cons_self) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))

theorem aux_evaluation (s t : K) (vs : List K) (H : ThinWave K) (V : K)
    (e : (thinEntry s t 0 0+thinEntry s t 1 1) H=V • H)
    (reg : ∀ v∈vs,distinctWeight s (t/v)≠0) (ds : List (Fin 2)) (len : ds.length=vs.length) :
    auxTransfer s t vs (fun cs => H (siteColours vs cs)) ds=(V/vacuumFactor distinctWeight s t vs)*H (siteColours vs ds) := by
  let b := vacuumFactor distinctWeight s t vs
  have nz : b≠0 := vacuumFactor_nonzero s t vs reg
  apply mul_left_cancel₀ nz
  change b*(∑ a,auxEntry s t a a vs _ ds)=_
  rw [Finset.mul_sum]
  have term (a : Fin 2) := aux_entry_physical s t a a vs ds H len reg
  simp_rw [show ∀ a : Fin 2,b*auxEntry s t a a vs (fun cs => H (siteColours vs cs)) ds=thinEntry s t a a H (siteColours vs ds) from term]
  rw [Fin.sum_univ_two]
  calc
    _=V*H (siteColours vs ds) := congrFun e (siteColours vs ds)
    _=_ := by dsimp only [b] at nz ⊢; field_simp

theorem aux_spectral_evaluation (s v : K) (hv : v≠0) (hs : 1-s^6≠0) (vs : List K) (H : ThinWave K) (C : K)
    (e : (thinEntry s v 0 0+thinEntry s v 1 1) H=((1-s^6)*vacuumFactor distinctWeight s v vs*C) • H)
    (reg : ∀ k∈vs,distinctWeight s (v/k)≠0) (d : Fin 2) (ds : List (Fin 2)) (len : ds.length=vs.length) :
    (∑ c : Fin 2,auxEntry s v d c vs (fun cs => H (siteColours (v::vs) (c::cs))) ds)=
      C*H (siteColours (v::vs) (d::ds)) := by
  let P := vacuumFactor distinctWeight s v vs
  let Z := siteColours vs ds
  have np : P≠0 := vacuumFactor_nonzero s v vs reg
  have atSite := thin_spectral_site s v hv d Z H
  rw [Fin.sum_univ_two] at atSite
  have eval := congrFun e (Z++[(v,d)])
  change thinEntry s v 0 0 H (Z++[(v,d)])+thinEntry s v 1 1 H (Z++[(v,d)])=
      ((1-s^6)*P*C)*H (Z++[(v,d)]) at eval
  rw [atSite] at eval
  have h : (∑ c : Fin 2,thinEntry s v d c (fun ys => H (ys++[(v,c)])) Z)=P*(C*H (Z++[(v,d)])) := by
    apply mul_left_cancel₀ hs
    simpa only [mul_assoc] using eval
  apply mul_left_cancel₀ np
  rw [Finset.mul_sum]
  have term (c : Fin 2) : P*auxEntry s v d c vs (fun cs => H (siteColours (v::vs) (c::cs))) ds=
      thinEntry s v d c (fun ys => H (ys++[(v,c)])) Z := by
    simpa only [P,Z,siteColours,List.zip_cons_cons,List.reverse_cons] using aux_entry_physical s v d c vs ds (fun ys => H (ys++[(v,c)])) len reg
  simp_rw [term]
  simpa only [siteColours,List.zip_cons_cons,List.reverse_cons,Z] using h

theorem nestedValue_at_site (s v : K) (hv : v≠0) (vs ws : List K) :
    nestedValue s v (v::vs) ws=(1-s^6)*vacuumFactor equalWeight s v vs*scatteringProduct (forwardF s) v ws := by
  simp [nestedValue,vacuumFactor,div_self hv,equalWeight,distinctWeight]

end Baxter.XYZ.Honeycomb.Bethe
