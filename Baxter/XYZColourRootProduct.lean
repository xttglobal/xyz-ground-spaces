/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootFixed
import Mathlib.FieldTheory.KummerExtension
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Real Polynomial
namespace Baxter.XYZ.Honeycomb.Bethe

def circleValue (v : ℝ) : ℂ := Complex.exp (2*(v:ℂ)*Complex.I)

/-- The two equal contributions of a symmetric even nested root family at
the honeycomb spectral parameter, in crystal-normalized units. -/
def rootProduct {m : ℕ} (r : ℝ) (v : Fin m → ℝ) :=
  2*∏ i,‖1-(r:ℂ)^2*circleValue (v i)‖/‖1-circleValue (v i)‖

theorem center_denominator {m : ℕ} (hm : 0<m) (he : Even m) :
    (∏ i : Fin m,‖1-circleValue (center i)‖)=2 := by
  let z := Complex.exp (2*(π:ℂ)*Complex.I/m)
  let a := Complex.exp ((π:ℂ)*Complex.I/m)*(-1)
  have nz : (m:ℂ)≠0 := by exact_mod_cast hm.ne'
  have ap : a^m=(-1:ℂ) := by
    dsimp [a]
    rw [mul_pow,he.neg_one_pow,mul_one,←Complex.exp_nat_mul]
    rw [show (m:ℂ)*((π:ℂ)*Complex.I/m)=π*Complex.I by field_simp]
    exact Complex.exp_pi_mul_I
  have seq (i : Fin m) : circleValue (center i)=z^(i:ℕ)*a := by
    unfold circleValue center
    dsimp [z,a]
    push_cast
    rw [←Complex.exp_nat_mul,←Complex.exp_neg_pi_mul_I,←Complex.exp_add,←Complex.exp_add]
    congr 1; field_simp; ring
  have poly := X_pow_sub_C_eq_prod (Complex.isPrimitiveRoot_exp m hm.ne') hm ap
  have h := congrArg (Polynomial.eval (1:ℂ)) poly
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_pow,one_pow,
    Polynomial.eval_prod,sub_neg_eq_add] at h
  change (1:ℂ)+1=∏ i ∈ Finset.range m,(1-z^i*a) at h
  rw [←Fin.prod_univ_eq_prod_range] at h
  rw [←norm_prod]
  simp only [seq]
  rw [←h]
  norm_num

theorem rootProduct_crystal {m : ℕ} (hm : 0<m) (he : Even m) :
    rootProduct 0 (center (m:=m))=1 := by
  simp only [rootProduct,Complex.ofReal_zero,zero_pow (by decide : 2≠0),zero_mul,sub_zero,norm_one,
    Finset.prod_div_distrib,Finset.prod_const_one,center_denominator hm he]
  norm_num

theorem rootProduct_positive {m : ℕ} {r : ℝ} (h0 : 0≤r) (h1 : r<1) (v : Fin m → ℝ)
    (hv : ∀ i,circleValue (v i)≠1) : 0<rootProduct r v := by
  apply mul_pos (by norm_num)
  apply Finset.prod_pos
  intro i _
  have circ : ‖circleValue (v i)‖=1 := by simp [circleValue,Complex.norm_exp,Complex.mul_re]
  have lt : ‖(r:ℂ)^2*circleValue (v i)‖<1 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg h0,circ,mul_one]
    exact pow_lt_one₀ h0 h1 (by decide)
  apply div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr ?_)) (norm_pos_iff.mpr (sub_ne_zero.mpr (hv i).symm))
  intro h
  rw [←h,norm_one] at lt
  exact lt_irrefl _ lt

theorem continuous_rootProduct {B : Type*} [TopologicalSpace B] {m : ℕ} (r : B → ℝ)
    (v : B → Fin m → ℝ) (hr : Continuous r) (hv : ∀ i,Continuous fun b => v b i)
    (hn : ∀ b i,circleValue (v b i)≠1) : Continuous (fun b => rootProduct (r b) (v b)) := by
  unfold rootProduct
  apply Continuous.const_mul
  apply continuous_finsetProd
  intro i _
  apply Continuous.div
  · unfold circleValue; fun_prop
  · unfold circleValue; fun_prop
  · intro b
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hn b i).symm)

end Baxter.XYZ.Honeycomb.Bethe

