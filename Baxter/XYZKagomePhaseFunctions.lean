/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomePhaseRational
import Baxter.XYZKagomeOrderedRootCoefficients

/-! Trace and norm of a polynomial coefficient along the two ordered
completions of a fixed first phase coordinate. -/
noncomputable section
open Polynomial
namespace Baxter.XYZ.Collision

def phaseFractions (z : ℂ) : Subring (ℂ → ℂ) where
  carrier := {f | ∃ (a : ℕ) (p : ℂ[X]),∀ u,(phaseDenom z).eval u≠0 → p.eval u=((phaseDenom z).eval u)^a*f u}
  one_mem' := ⟨0,1,by simp⟩
  zero_mem' := ⟨0,0,by simp⟩
  add_mem' := by
    rintro f g ⟨a,p,h⟩ ⟨b,q,H⟩
    exact ⟨a+b,p*(phaseDenom z)^b+q*(phaseDenom z)^a,fun u hu => by
      simp only [eval_add,eval_mul,eval_pow,Pi.add_apply,pow_add,h _ hu,H _ hu]; ring⟩
  mul_mem' := by
    rintro f g ⟨a,p,h⟩ ⟨b,q,H⟩
    exact ⟨a+b,p*q,fun u hu => by simp only [eval_mul,h _ hu,H _ hu,Pi.mul_apply,pow_add]; ring⟩
  neg_mem' := by
    rintro f ⟨a,p,h⟩
    exact ⟨a,-p,fun u hu => by simp [h _ hu]⟩

private theorem fraction_coordinate (z : ℂ) : (fun u : ℂ => u)∈phaseFractions z := ⟨0,X,by simp⟩
private theorem fraction_constant (z a : ℂ) : (fun _ : ℂ => a)∈phaseFractions z := ⟨0,C a,by simp⟩

private theorem sum_fraction (z : ℂ) : pairSum z∈phaseFractions z := by
  refine ⟨1,X*C (z^2-1),fun u h => ?_⟩
  have ne : 1-z*u^2≠0 := by simpa only [phaseDenom,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X] using h
  simp only [phaseDenom,pairSum,eval_mul,eval_X,eval_C,eval_pow,eval_one,eval_sub,pow_one]; rw [mul_comm (1-z*u^2),div_mul_cancel₀ _ ne]

private theorem prod_fraction (z : ℂ) : pairProd z∈phaseFractions z := by
  refine ⟨1,X^2-C z,fun u h => ?_⟩
  have ne : 1-z*u^2≠0 := by simpa only [phaseDenom,eval_sub,eval_one,eval_mul,eval_C,eval_pow,eval_X] using h
  simp only [phaseDenom,pairProd,eval_mul,eval_X,eval_C,eval_pow,eval_one,eval_sub,pow_one]; rw [mul_comm (1-z*u^2),div_mul_cancel₀ _ ne]

private theorem central_representation (z : ℂ) (hz : z^2≠1) (p : MvPolynomial (Fin 3) ℂ) :
    ∃ a∈phaseFractions z,∃ b∈phaseFractions z,∀ u v w,OrderedRoots z u v w →
      MvPolynomial.aeval ![u,v,w] p=a u+b u*v := by
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨fun _ => r,fraction_constant _ _,0,(phaseFractions z).zero_mem,by simp⟩
  | add p q hp hq =>
    obtain ⟨a,ha,b,hb,H⟩ := hp
    obtain ⟨c,hc,d,hd,J⟩ := hq
    refine ⟨a+c,(phaseFractions z).add_mem ha hc,b+d,(phaseFractions z).add_mem hb hd,fun u v w h => ?_⟩
    simp only [map_add,H _ _ _ h,J _ _ _ h,Pi.add_apply]; ring
  | mul_X p i hp =>
    obtain ⟨a,ha,b,hb,H⟩ := hp
    let K := phaseFractions z
    fin_cases i
    · exact ⟨a*(fun u => u),K.mul_mem ha (fraction_coordinate _),b*(fun u => u),K.mul_mem hb (fraction_coordinate _),
        fun u v w h => by rw [map_mul,H _ _ _ h]; simp; ring⟩
    · refine ⟨-(b*pairProd z),K.neg_mem (K.mul_mem hb (prod_fraction _)),a+b*pairSum z,
        K.add_mem ha (K.mul_mem hb (sum_fraction _)),fun u v w h => ?_⟩
      obtain ⟨s,t⟩ := roots_sum_prod hz h
      rw [map_mul,H _ _ _ h]; simp [←s,←t]; ring
    · refine ⟨a*pairSum z+b*pairProd z,K.add_mem (K.mul_mem ha (sum_fraction _)) (K.mul_mem hb (prod_fraction _)),
        -a,K.neg_mem ha,fun u v w h => ?_⟩
      obtain ⟨s,t⟩ := roots_sum_prod hz h
      rw [map_mul,H _ _ _ h]; simp [←s,←t]; ring

theorem phase_trace_norm (z : ℂ) (hz : z^2≠1) (p : MvPolynomial (Fin 3) ℂ) :
    ∃ f∈phaseFractions z,∃ g∈phaseFractions z,∀ u v w,OrderedRoots z u v w →
      MvPolynomial.aeval ![u,v,w] p+MvPolynomial.aeval ![u,w,v] p=f u ∧
      MvPolynomial.aeval ![u,v,w] p*MvPolynomial.aeval ![u,w,v] p=g u := by
  obtain ⟨a,ha,b,hb,H⟩ := central_representation z hz p
  let K := phaseFractions z
  refine ⟨a+a+b*pairSum z,K.add_mem (K.add_mem ha ha) (K.mul_mem hb (sum_fraction _)),
    a*a+a*b*pairSum z+b*b*pairProd z,K.add_mem (K.add_mem (K.mul_mem ha ha) (K.mul_mem (K.mul_mem ha hb)
      (sum_fraction _))) (K.mul_mem (K.mul_mem hb hb) (prod_fraction _)),fun u v w h => ?_⟩
  have h' : OrderedRoots z u w v := ⟨by linear_combination h.1,by linear_combination h.2⟩
  obtain ⟨s,t⟩ := roots_sum_prod hz h
  rw [H _ _ _ h,H _ _ _ h']
  simp only [Pi.add_apply,Pi.mul_apply,←s,←t]
  constructor <;> ring

end Baxter.XYZ.Collision
