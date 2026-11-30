/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootSigns
import Baxter.XYZColourRapidityRegular

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem wanted_forward {s u : ℂ} (hs : s≠0) (hu : u≠0) (vs : List ℂ)
    (diff : ∀ v∈vs,v^6≠u^6) :
    wantedProduct s u vs=scatteringProduct (forwardF s) u vs := by
  apply congrArg List.prod
  exact List.map_congr_left fun v hv => (forwardF_ratio s u v hs hu (diff v hv)).symm

private theorem vacuum_backward {s u : ℂ} (hs : s≠0) (vs : List ℂ)
    (non : ∀ v∈vs,v≠0) (diff : ∀ v∈vs,u^6≠v^6) :
    vacuumFactor equalWeight s u vs/vacuumFactor distinctWeight s u vs=scatteringProduct (backwardF s) u vs := by
  induction vs with
  | nil => simp [vacuumFactor,scatteringProduct]
  | cons v vs ih =>
    simp only [vacuumFactor,List.map_cons,List.prod_cons,scatteringProduct]
    rw [mul_div_mul_comm]
    apply congrArg₂ (·*·)
    · exact (forwardF_ratio s v u hs (non v List.mem_cons_self) (diff v List.mem_cons_self)).symm
    · exact ih (fun z hz => non z (List.mem_cons_of_mem _ hz)) (fun z hz => diff z (List.mem_cons_of_mem _ hz))

private theorem scattering_ofFn {d : ℕ} (F : ℂ → ℂ → ℂ) (u : ℂ) (v : Fin d → ℂ) :
    scatteringProduct F u (List.ofFn v)=∏ j,F u (v j) := by
  simp [scatteringProduct,List.map_ofFn,List.prod_ofFn]

/-- The radial sixth-root lifts of the even reflected logarithmic
solution satisfy both levels of the finite algebraic Bethe equations. -/
theorem physical_on_shell {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) (s1 : s<1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eqs : RealRootEquations (s^3) w) :
    outerRoots (s:ℂ) (3*(2*n)) (outerRapidities (s^3) w) (innerRapidities (s^3) w) ∧
      nestedRoots (s:ℂ) (outerRapidities (s^3) w) (innerRapidities (s^3) w) := by
  classical
  let r := s^3
  let m := 2*n
  let X (i : Fin (2*m)) := circleValue (w.1 i)
  let Y (i : Fin m) := circleValue (w.2 i)
  let V (i : Fin (2*m)) := physicalRapidity r (w.1 i)
  let W (i : Fin m) := physicalRapidity (r^2) (w.2 i)
  let vs := List.ofFn V
  let ws := List.ofFn W
  have hr : 0<r := pow_pos hs _
  have hR : r<1 := pow_lt_one₀ hs.le s1 (by decide)
  have reg := physical_roots_regular (by omega) hs s1 symm eqs
  have all := even_root_scattering hr hR eqs
  have circles := equations_circle_injective (by omega) symm eqs
  have Hvs : vs.Nodup := reg.simple.of_append_left
  have Hws : ws.Nodup := reg.simple.of_append_right
  have outer (i : Fin (2*m)) : V i∈vs := List.mem_ofFn.mpr ⟨i,rfl⟩
  have inner (i : Fin m) : W i∈ws := List.mem_ofFn.mpr ⟨i,rfl⟩
  constructor
  · intro v hv
    obtain ⟨i,rfl⟩ := (outerRapidities_mem r w v).mp hv
    let u := V i
    let rest := vs.erase u
    let P := Finset.univ.erase i
    let B (j : Fin (2*m)) := backwardF (s:ℂ) u (V j)
    let C (j : Fin (2*m)) := -(scattering (r^2) (X i/X j))⁻¹
    let G (j : Fin m) := -(scattering r (X i/Y j))⁻¹
    let a := -scattering r (X i)
    have perm := List.perm_cons_erase (outer i)
    have clean : u∉rest := (List.nodup_cons.mp (perm.nodup_iff.mp Hvs)).1
    have inR (v : ℂ) (hv : v∈rest) : v∈vs := perm.mem_iff.mpr (List.mem_cons_of_mem _ hv)
    have diff (v : ℂ) (hv : v∈rest) : u^6≠v^6 := by
      intro h
      have e : u=v := reg.powers (Or.inl (outer i)) (Or.inl (inR v hv)) h
      exact clean (Eq.mpr (congrArg (fun t : ℂ => t∈rest) e) hv)
    have fwd : wantedProduct (s:ℂ) u rest=(∏ j∈P,B j)*(∏ j∈P,C j) := by
      rw [wanted_forward reg.deformation (reg.nonzero _ (Or.inl (outer i))) _ (fun z hz => (diff z hz).symm)]
      rw [scatteringProduct,erase_label_product V (List.nodup_ofFn.mp Hvs),←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      exact scattering_same_level hs s1 hr _ _ (fun h => (Finset.mem_erase.mp hj).1 (circles.1 h).symm)
    have back : vacuumFactor equalWeight (s:ℂ) u rest/vacuumFactor distinctWeight (s:ℂ) u rest=∏ j∈P,B j := by
      rw [vacuum_backward reg.deformation rest (fun z hz => reg.nonzero _ (Or.inl (inR z hz))) diff]
      exact erase_label_product V (List.nodup_ofFn.mp Hvs) i _
    have mixed : scatteringProduct (forwardF (s:ℂ)) u ws=∏ j,G j := by
      rw [scattering_ofFn _ _ W]
      exact Finset.prod_congr rfl fun j _ => (scattering_cross_level hs s1 (w.1 i) (w.2 j)).1
    have site : equalWeight (s:ℂ) u=a*distinctWeight (s:ℂ) u :=
      (div_eq_iff (reg.outerDistinct u (outer i))).mp (outer_site_ratio hs s1 (w.1 i))
    change equalWeight (s:ℂ) u^(3*m)*wantedProduct (s:ℂ) u rest=
      distinctWeight (s:ℂ) u^(3*m)*(vacuumFactor equalWeight (s:ℂ) u rest/vacuumFactor distinctWeight (s:ℂ) u rest*
        scatteringProduct (forwardF (s:ℂ)) u ws)
    rw [site,mul_pow,fwd,back,mixed,←show a^(3*m)*(∏ j∈P,C j)=∏ j,G j from all.1 i]
    ring
  · intro v hv
    obtain ⟨i,rfl⟩ := (innerRapidities_mem r w v).mp hv
    let u := W i
    let rest := ws.erase u
    let P := Finset.univ.erase i
    let B (j : Fin m) := backwardF (s:ℂ) u (W j)
    let C (j : Fin m) := -(scattering (r^2) (Y i/Y j))⁻¹
    let G (j : Fin (2*m)) := -scattering r (Y i/X j)
    have cross (v : ℂ) (hv : v∈vs) : u^6≠v^6 := by
      intro h
      have e := reg.powers (Or.inr (inner i)) (Or.inl hv) h
      exact (List.nodup_append'.mp reg.simple).2.2 (e.symm ▸ hv) (inner i)
    have nz (v : ℂ) (hv : v∈vs) := reg.nonzero v (Or.inl hv)
    have vd := vacuumFactor_nonzero (s:ℂ) u vs (fun v hv => distinct_ratio_ne reg.deformation (nz v hv) (cross v hv))
    have value : vacuumFactor equalWeight (s:ℂ) u vs=(∏ j,G j)*vacuumFactor distinctWeight (s:ℂ) u vs := by
      apply (div_eq_iff vd).mp
      rw [vacuum_backward reg.deformation vs nz cross,scattering_ofFn _ _ V]
      exact Finset.prod_congr rfl fun j _ => (scattering_cross_level hs s1 (w.1 j) (w.2 i)).2
    have front : scatteringProduct (forwardF (s:ℂ)) u rest=(∏ j∈P,B j)*(∏ j∈P,C j) := by
      rw [scatteringProduct,erase_label_product W (List.nodup_ofFn.mp Hws),←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      exact scattering_same_level hs s1 (sq_pos_of_pos hr) _ _ (fun h => (Finset.mem_erase.mp hj).1 (circles.2 h).symm)
    have rear : scatteringProduct (backwardF (s:ℂ)) u rest=∏ j∈P,B j :=
      erase_label_product W (List.nodup_ofFn.mp Hws) i _
    change vacuumFactor equalWeight (s:ℂ) u vs*scatteringProduct (forwardF (s:ℂ)) u rest=
      vacuumFactor distinctWeight (s:ℂ) u vs*scatteringProduct (backwardF (s:ℂ)) u rest
    rw [value,front,rear]
    calc _ = ((∏ j,G j)*(∏ j∈P,C j))*(vacuumFactor distinctWeight (s:ℂ) u vs*∏ j∈P,B j) := by ring
         _ = _ := by rw [show (∏ j,G j)*(∏ j∈P,C j)=1 from all.2 i,one_mul]

end Baxter.XYZ.Honeycomb.Bethe

