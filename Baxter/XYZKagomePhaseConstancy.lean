/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhaseFunctions
import Baxter.XYZKagomeNormalizationSections

/-! Global zero-twist coefficients on an ordered colouring component.
The two scalar symmetric functions on the base have no poles, and a
ramified fibre identifies both possible ordered values. -/
noncomputable section
open Polynomial
namespace Baxter.XYZ.Collision

private theorem inverse_regular {z u : ℂ} (hu : u≠0) (up : (phaseInverseDenom z).eval u≠0) :
    (phaseDenom z).eval u⁻¹≠0 := by
  intro h
  simp [phaseDenom] at h
  apply up
  simp [phaseInverseDenom]
  field_simp at h
  linear_combination h

private theorem fraction_compatibility {z : ℂ} (hz : z^2≠1) {f g : ℂ → ℂ}
    (hf : f∈phaseFractions z) (hg : g∈phaseFractions z)
    (h : ∀ u : ℂ,u≠0 → (phaseDenom z).eval u≠0 → (phaseInverseDenom z).eval u≠0 → f u=g u⁻¹) :
    ∃ r : ℂ,∀ u,(phaseDenom z).eval u≠0 → f u=r := by
  obtain ⟨a,p,hp⟩ := hf
  obtain ⟨b,q,hq⟩ := hg
  obtain ⟨r,hr⟩ := phase_rational_constant z hz p q a b (fun u hu ud up => by
    rw [hp u ud,hq _ (inverse_regular hu up),h u hu ud up]; ring)
  refine ⟨r,fun u hu => ?_⟩
  apply mul_left_cancel₀ (pow_ne_zero a hu)
  rw [←hp u hu,hr,eval_mul,eval_pow,eval_C]

private theorem complete_pair {z u : ℂ} (ud : (phaseDenom z).eval u≠0) (up : (phaseInverseDenom z).eval u≠0) :
    ∃ v w : ℂ,v≠0 ∧ w≠0 ∧ OrderedRoots z u v w := by
  let S := pairSum z u
  let P := pairProd z u
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (S^2-4*P) (by decide : 0<2)
  let v := (S+d)/2
  let w := (S-d)/2
  have es : v+w=S := by dsimp [v,w]; ring
  have ep : v*w=P := by dsimp [v,w]; linear_combination -hd/4
  have d0 : 1-z*u^2≠0 := by simpa [phaseDenom] using ud
  have p0 : P≠0 := div_ne_zero (by simpa [phaseInverseDenom] using up) d0
  have nv : v*w≠0 := ep ▸ p0
  refine ⟨v,w,left_ne_zero_of_mul nv,right_ne_zero_of_mul nv,?_,?_⟩
  · calc
      z+u*v+v*w+w*u=z+u*(v+w)+v*w := by ring
      _=0 := by rw [es,ep]; dsimp [S,P,pairSum,pairProd]; field_simp [d0]; ring
  · calc
      u+v+w+z*u*v*w=u+(v+w)+z*u*(v*w) := by ring
      _=0 := by rw [es,ep]; dsimp [S,P,pairSum,pairProd]; field_simp [d0,show 1-u^2*z≠0 by rwa [mul_comm (u^2) z]]; ring

private theorem inverse_roots {z u v w : ℂ} (hu : u≠0) (hv : v≠0) (hw : w≠0) (h : OrderedRoots z u v w) :
    OrderedRoots z u⁻¹ v⁻¹ w⁻¹ := by
  constructor <;> field_simp <;> first | linear_combination h.1 | linear_combination h.2

/-- Equality of a pair of finite and reciprocal chart functions on the
overlap implies that each function is constant on the entire ordered phase curve. -/
theorem ordered_function_constant {z : ℂ} (hz : z^2≠1) (ram : ∃ b a : ℂ,OrderedRoots z b a a)
    (p q : MvPolynomial (Fin 3) ℂ)
    (transition : ∀ u v w : ℂ,OrderedRoots z u v w → u≠0 → v≠0 → w≠0 →
      MvPolynomial.aeval ![u,v,w] p=MvPolynomial.aeval ![u⁻¹,v⁻¹,w⁻¹] q) :
    ∃ r : ℂ,∀ u v w : ℂ,OrderedRoots z u v w → MvPolynomial.aeval ![u,v,w] p=r := by
  obtain ⟨F,hF,G,hG,trace⟩ := phase_trace_norm z hz p
  obtain ⟨T,hT,U,hU,trq⟩ := phase_trace_norm z hz q
  have sub (u : ℂ) (hu : u≠0) (ud : (phaseDenom z).eval u≠0) (up : (phaseInverseDenom z).eval u≠0) :
      F u=T u⁻¹ ∧ G u=U u⁻¹ := by
    obtain ⟨v,w,hv,hw,h⟩ := complete_pair ud up
    have h' : OrderedRoots z u w v := ⟨by linear_combination h.1,by linear_combination h.2⟩
    have H := trace u v w h
    have Q := trq _ _ _ (inverse_roots hu hv hw h)
    rw [transition _ _ _ h hu hv hw,transition _ _ _ h' hu hw hv] at H
    exact ⟨H.1.symm.trans Q.1,H.2.symm.trans Q.2⟩
  obtain ⟨t,ht⟩ := fraction_compatibility hz hF hT (fun u hu ud up => (sub u hu ud up).1)
  obtain ⟨r,hr⟩ := fraction_compatibility hz hG hU (fun u hu ud up => (sub u hu ud up).2)
  obtain ⟨b,a,hba⟩ := ram
  have h0 := trace b a a hba
  have db : (phaseDenom z).eval b≠0 := by simpa [phaseDenom] using roots_denominator hz hba
  rw [ht b db,hr b db] at h0
  let value := MvPolynomial.aeval ![b,a,a] p
  refine ⟨value,fun u v w h => ?_⟩
  let X := MvPolynomial.aeval ![u,v,w] p
  let Y := MvPolynomial.aeval ![u,w,v] p
  have H := trace u v w h
  have du : (phaseDenom z).eval u≠0 := by simpa [phaseDenom] using roots_denominator hz h
  rw [ht u du,hr u du] at H
  have s : X+Y=value+value := H.1.trans h0.1.symm
  have p' : X*Y=value*value := H.2.trans h0.2.symm
  apply sub_eq_zero.mp
  apply eq_zero_of_pow_eq_zero (n:=2)
  change (X-value)^2=0
  linear_combination X*s-p'

theorem physical_ordered_constant (z : ℝ) (hz : 0<z) (h1 : z<1) (p q : MvPolynomial (Fin 3) ℂ)
    (h : ∀ u v w : ℂ,OrderedRoots z u v w → u≠0 → v≠0 → w≠0 →
      MvPolynomial.aeval ![u,v,w] p=MvPolynomial.aeval ![u⁻¹,v⁻¹,w⁻¹] q) :
    ∃ r : ℂ,∀ u v w : ℂ,OrderedRoots z u v w → MvPolynomial.aeval ![u,v,w] p=r := by
  obtain ⟨a,_,⟨A⟩⟩ := physical_arcs z hz h1
  let B := A 0
  have F := congrArg PowerSeries.constantCoeff B.first
  have G := congrArg PowerSeries.constantCoeff B.second
  have ex : OrderedRoots (z:ℂ) (PowerSeries.constantCoeff B.singleton) (a 0) (a 0) := by
    constructor
    · simpa [B.center_at_zero] using F
    · simpa [B.center_at_zero] using G
  apply ordered_function_constant _ ⟨_,_,ex⟩ p q h
  exact_mod_cast (show z^2≠1 by nlinarith)

end Baxter.XYZ.Collision
