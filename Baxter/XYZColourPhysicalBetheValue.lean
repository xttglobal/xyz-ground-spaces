/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourPhysicalRatios
import Baxter.XYZColourRapidityRegular
import Baxter.XYZColourBethePopulation

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe

private theorem specialized_value {s : ℝ} (hs : 0<s) (h1 : s<1) {m : ℕ} (hm : 0<m)
    (vs ws : List ℂ) (non : vacuumFactor distinctWeight (s:ℂ) s vs≠0) :
    betheValue (s:ℂ) s (3*m) vs ws/rowFactor s (3*m)=
      ((s^3:ℝ):ℂ)^m*(vacuumFactor equalWeight (s:ℂ) s vs/vacuumFactor distinctWeight (s:ℂ) s vs*
        scatteringProduct (forwardF (s:ℂ)) s ws+scatteringProduct (backwardF (s:ℂ)) s ws) := by
  let d := -((s:ℂ)^2)*(1-(s:ℂ)^6)
  have d0 : d≠0 := by
    have p : 0<(1-s^6) := sub_pos.mpr (pow_lt_one₀ hs.le h1 (by decide))
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (by exact_mod_cast hs.ne'))) (by exact_mod_cast p.ne')
  have a : equalWeight (s:ℂ) s=0 := sub_self _
  have b : distinctWeight (s:ℂ) s=(s:ℂ)*d := by dsimp [distinctWeight,d]; ring
  simp only [betheValue,nestedValue,a,zero_pow (by omega : 3*m≠0),zero_mul,zero_add,b,mul_pow]
  change ((s:ℂ)^(3*m)*d^(3*m))*(_/_)/d^(3*m)=_
  push_cast
  rw [show (s:ℂ)^(3*m)=((s:ℂ)^3)^m by rw [pow_mul]]
  field_simp [non,pow_ne_zero (3*m) d0]

/-- The two surviving terms of the finite Bethe transfer reduce to
the positive second-level root product on each reflected even solution. -/
theorem physical_bethe_value {n : ℕ} (hn : 0<n) {s : ℝ} (hs : 0<s) (h1 : s<1)
    {w : Roots (2*n)} (symm : reflectRoots w=w) (eqs : RealRootEquations (s^3) w) :
    betheValue (s:ℂ) s (3*(2*n)) (outerRapidities (s^3) w) (innerRapidities (s^3) w)/
      rowFactor s (3*(2*n))=(rootProduct (s^3) w.2:ℂ) := by
  let m := 2*n
  let r := s^3
  let vs := outerRapidities r w
  let ws := innerRapidities r w
  have hr : 0<r := pow_pos hs _
  have hR : r<1 := pow_lt_one₀ hs.le h1 (by decide)
  have snz : (s:ℂ)≠0 := by exact_mod_cast hs.ne'
  have poles := physical_rapidity_poles hn hs h1 symm eqs
  have nz (v : ℂ) (hv : v∈vs) : v≠0 := by
    obtain ⟨i,rfl⟩ := (outerRapidities_mem _ _ _).mp hv
    exact physicalRapidity_ne_zero hr _
  have vd : vacuumFactor distinctWeight (s:ℂ) s vs≠0 := vacuumFactor_nonzero _ _ _ (fun v hv =>
    distinct_ratio_ne snz (nz v hv) (poles.1 v hv))
  have U (i) : w.1 i.rev= -(w.1 i) := by
    have H := congrArg (fun a : Roots m => a.1 i) symm
    change -(w.1 i.rev)=w.1 i at H; linarith
  have V (i) : w.2 i.rev= -(w.2 i) := by
    have H := congrArg (fun a : Roots m => a.2 i) symm
    change -(w.2 i.rev)=w.2 i at H; linarith
  have vratio : vacuumFactor equalWeight (s:ℂ) s vs/vacuumFactor distinctWeight (s:ℂ) s vs=1 := by
    simp only [vacuumFactor,vs,outerRapidities,List.map_ofFn,List.prod_ofFn,Function.comp_apply,←Finset.prod_div_distrib]
    rw [←outerFactor_product hr.le hR w.1 U]
    apply Finset.prod_congr rfl
    intro i _
    let v := physicalRapidity r (w.1 i)
    have inV : v∈vs := (outerRapidities_mem _ _ _).mpr ⟨i,rfl⟩
    exact (forwardF_ratio (s:ℂ) v s snz (nz v inV) (poles.1 v inV)).symm.trans (outer_vacuum_ratio hs h1 _)
  have inn (i : Fin m) := inner_physical_ratios hs (w.2 i) (equations_rootProduct_regular hn symm eqs i)
  have rep (F : ℂ → ℂ) (G : ℝ → ℂ)
      (H : ∀ i,(r:ℂ)*F (physicalRapidity (r^2) (w.2 i))=G (w.2 i)) :
      (r:ℂ)^m*(ws.map F).prod=∏ i,G (w.2 i) := by
    simp only [ws,innerRapidities,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    exact (show (r:ℂ)^m*(∏ i,F (physicalRapidity (r^2) (w.2 i)))=
        ∏ i,(r:ℂ)*F (physicalRapidity (r^2) (w.2 i)) by
      rw [Finset.prod_mul_distrib]; simp [m]).trans (Finset.prod_congr rfl fun i _ => H i)
  rw [specialized_value hs h1 (by omega) _ _ vd,vratio,one_mul,mul_add]
  exact (congrArg₂ (·+·) (rep _ _ fun i => (inn i).1) (rep _ _ fun i => (inn i).2)).trans
    (innerFactor_sum r _ V)

end Baxter.XYZ.Honeycomb.Bethe

