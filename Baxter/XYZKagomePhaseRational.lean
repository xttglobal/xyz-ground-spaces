/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-! A rational function of the first phase slope which is regular on
the finite and reciprocal ordered-triangle charts is constant. -/
noncomputable section
open Polynomial
namespace Baxter.XYZ.Collision

def phaseDenom (z : ℂ) : ℂ[X] := 1-C z*X^2

def phaseInverseDenom (z : ℂ) : ℂ[X] := X^2-C z

private theorem denom_ne_zero (z : ℂ) : phaseDenom z≠0 := by
  intro h
  have H := congrArg (Polynomial.eval 0) h
  simp [phaseDenom] at H

private theorem inverse_ne_zero (z : ℂ) : phaseInverseDenom z≠0 :=
  (monic_X_pow_sub_C z (by decide : 2≠0)).ne_zero

private theorem denom_coprime (z : ℂ) (hz : z^2≠1) :
    IsCoprime (phaseDenom z) (phaseInverseDenom z) ∧ IsCoprime (phaseDenom z) X := by
  refine ⟨⟨C ((1-z^2)⁻¹),C (z*(1-z^2)⁻¹),?_⟩,⟨1,C z*X,?_⟩⟩
  · have h : C (1-z^2)*C ((1-z^2)⁻¹)=(1:ℂ[X]) := by
      rw [←map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr hz.symm),map_one]
    rw [←h]
    simp only [phaseDenom,phaseInverseDenom,map_mul,map_sub,map_one,map_pow]
    ring
  · unfold phaseDenom; ring

private theorem reverse_eval (q : ℂ[X]) {u : ℂ} (hu : u≠0) :
    q.reverse.eval u = u^q.natDegree*q.eval u⁻¹ := by
  letI := invertibleOfNonzero (inv_ne_zero hu)
  have H := eval₂_reverse_mul_pow (RingHom.id ℂ) (u⁻¹) q
  simp only [invOf_eq_inv,inv_inv,eval₂_id] at H
  rw [←H,inv_pow]
  field_simp

/-- Compatibility on nonzero generic fibres yields the
polynomial identity clearing both chart denominators, including infinity. -/
theorem phase_cross_identity (z : ℂ) (p q : ℂ[X]) (a b : ℕ)
    (h : ∀ u : ℂ,u≠0 → (phaseDenom z).eval u≠0 → (phaseInverseDenom z).eval u≠0 →
      p.eval u*((phaseDenom z).eval u⁻¹)^b=q.eval u⁻¹*((phaseDenom z).eval u)^a) :
    p*((phaseInverseDenom z)^b*X^q.natDegree)=
      q.reverse*X^(2*b)*(phaseDenom z)^a := by
  let C₀ := X*phaseDenom z*phaseInverseDenom z
  have hn : C₀≠0 := mul_ne_zero (mul_ne_zero X_ne_zero (denom_ne_zero z)) (inverse_ne_zero z)
  apply mul_left_cancel₀ hn
  apply Polynomial.funext
  intro u
  simp only [C₀,eval_mul,eval_pow,eval_X]
  by_cases u0 : u=0
  · simp [u0]
  by_cases ud : (phaseDenom z).eval u=0
  · simp [ud]
  by_cases up : (phaseInverseDenom z).eval u=0
  · simp [up]
  rw [reverse_eval _ u0]
  have H := h u u0 ud up
  have e : (phaseDenom z).eval u⁻¹*u^2=(phaseInverseDenom z).eval u := by
    simp [phaseDenom,phaseInverseDenom]; field_simp
  congr 1
  calc
    _=(p.eval u*((phaseDenom z).eval u⁻¹)^b)*(u^2)^b*u^q.natDegree := by rw [←e,mul_pow]; ring
    _=_ := by rw [H,pow_mul]; ring

set_option maxHeartbeats 1600000 in
theorem phase_rational_constant (z : ℂ) (hz : z^2≠1) (p q : ℂ[X]) (a b : ℕ)
    (h : ∀ u : ℂ,u≠0 → (phaseDenom z).eval u≠0 → (phaseInverseDenom z).eval u≠0 →
      p.eval u*((phaseDenom z).eval u⁻¹)^b=q.eval u⁻¹*((phaseDenom z).eval u)^a) :
    ∃ r : ℂ,p=(phaseDenom z)^a*C r := by
  have H := phase_cross_identity z p q a b h
  have D := denom_coprime z hz
  have dvd : (phaseDenom z)^a ∣ p :=
    (show IsCoprime ((phaseDenom z)^a) ((phaseInverseDenom z)^b*X^q.natDegree) from D.1.pow.mul_right D.2.pow).dvd_of_dvd_mul_right
      (show (phaseDenom z)^a ∣ p*((phaseInverseDenom z)^b*X^q.natDegree) from H ▸ dvd_mul_left _ _)
  obtain ⟨P,hp⟩ := dvd
  refine ⟨P.coeff 0,?_⟩
  by_cases p0 : P=0
  · simp [hp,p0]
  have eq : P*((phaseInverseDenom z)^b*X^q.natDegree)=q.reverse*X^(2*b) := by
    apply mul_left_cancel₀ (pow_ne_zero a (denom_ne_zero z))
    rw [←mul_assoc,←hp,H,mul_comm ((phaseDenom z)^a)]
  have nd := congrArg Polynomial.natDegree eq
  have ne := mul_ne_zero (pow_ne_zero b (inverse_ne_zero z)) (pow_ne_zero q.natDegree (X_ne_zero (R:=ℂ)))
  rw [natDegree_mul p0 ne,natDegree_mul (pow_ne_zero b (inverse_ne_zero z)) (pow_ne_zero _ X_ne_zero),
    natDegree_pow,natDegree_X_pow,show (phaseInverseDenom z).natDegree=2 from natDegree_X_pow_sub_C] at nd
  have bd := Polynomial.natDegree_mul_le (p:=q.reverse) (q:=X^(2*b))
  rw [natDegree_X_pow] at bd
  have Hq := q.reverse_natDegree_le
  have n : P.natDegree=0 := by omega
  rw [hp,eq_C_of_natDegree_eq_zero n]
  simp

end Baxter.XYZ.Collision
