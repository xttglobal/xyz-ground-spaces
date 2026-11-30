/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootWeightedKernels
import Baxter.XYZColourRootSignedQuadrature
import Baxter.XYZColourRootJacobian
import Baxter.XYZColourRootDiscrepancy

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Set

def waveIntegral (G : ℝ → ℝ) (a : ℝ) (k : ℕ) (θ : ℝ) :=
  (∫ t in a..a+π,testWave k θ t*G t)/π

theorem weighted_kernel_mode {d : ℕ} (N : ℝ) {s : ℝ} (hs : 0≤s) (hs1 : s<1) (q h : Fin d → ℝ) (a : ℝ) (k : ℕ) (θ : ℝ) :
    waveIntegral (kernelRow N s q h) a k θ=s^k*signedMoment N q h k θ := by
  cases k with
  | zero =>
    simp only [waveIntegral,signedMoment,testWave,Nat.cast_zero,Int.cast_zero,mul_zero,zero_mul,zero_add,pow_zero,one_mul,
      intervalIntegral.integral_const_mul,←Finset.sum_mul]
    rw [mul_div_assoc,kernelRow_integral N hs hs1 q h a]; ring
  | succ j =>
    exact kernelRow_moment N hs hs1 q h a j θ

theorem kernelRow_continuous {d : ℕ} (N : ℝ) {s : ℝ} (hs : 0≤s) (hs1 : s<1) (q h : Fin d → ℝ) :
    Continuous (kernelRow N s q h) :=
  (continuous_finsetSum _ (fun _ _ => continuous_const.mul ((phaseKernel_continuous hs hs1).comp
      (continuous_id.sub continuous_const)))).div_const N

theorem waveIntegral_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ) (k : ℕ) (θ : ℝ) :
    waveIntegral (fun t => f t-g t) a k θ=waveIntegral f a k θ-waveIntegral g a k θ := by
  have con : Continuous (testWave (k:ℤ) θ) := by fun_prop [testWave]
  unfold waveIntegral
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (f:=fun x => testWave k θ x*f x) (g:=fun x => testWave k θ x*g x)
    ((con.mul hf).intervalIntegrable _ _) ((con.mul hg).intervalIntegrable _ _),sub_div]

theorem tangent_quadrature_modes {m : ℕ} (hm : 0<m) {r : ℝ} (hr : 0≤r) (h1 : r<1)
    {w h : Roots m} (symm : reflectRoots w=w) (eqs : RealRootEquations r w) (null : gaudinApply r w h=0)
    {c B P Q : ℝ} (hc : 0<c) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q)
    (lo : ∀ t,c≤derivativeFirst r w t ∧ c≤derivativeSecond r w t)
    (bH : ∀ t,|(jacobianField r w h).1 t|≤B ∧ |(jacobianField r w h).2 t|≤B)
    (lH : ∀ x y,|(jacobianField r w h).1 x-(jacobianField r w h).1 y|≤Q*|x-y| ∧
      |(jacobianField r w h).2 x-(jacobianField r w h).2 y|≤Q*|x-y|)
    (lρ : ∀ x y,|derivativeFirst r w x-derivativeFirst r w y|≤P*|x-y| ∧ |derivativeSecond r w x-derivativeSecond r w y|≤P*|x-y|)
    (k : ℕ) (θ : ℝ) :
    let N := 3*(m:ℝ)
    let D := Q/c+B*P/c^2+B/c*(2*(k:ℝ))
    |signedMoment N w.1 h.1 k θ|≤(4/3)*(D*π/N) ∧ |signedMoment N w.2 h.2 k θ|≤(4/3)*(D*π/N) := by
  let a := -(π/2)
  have right : a+π=π/2 := by dsimp only [a]; ring
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have width : 0<π/(3*(m:ℝ)) := by positivity
  let N := 3*(m:ℝ)
  let D := Q/c+B*P/c^2+B/c*(2*(k:ℝ))
  let W := testWave k θ
  have cW : Continuous W := by dsimp only [W]; fun_prop [testWave]
  have lip (x y : ℝ) : |W x-W y|≤(2*(k:ℝ))*|x-y| := by
    apply (abs_cos_sub_cos_le _ _).trans
    simp only [Int.cast_natCast,add_sub_add_right_eq_sub,←mul_sub,abs_mul,abs_of_nonneg (show 0≤2*(k:ℝ) by positivity),le_refl]
  have H {d : ℕ} (F ρ G : ℝ → ℝ) (q z : Fin d → ℝ) (der : ∀ x,HasDerivAt F (ρ x) x) (cr : Continuous ρ)
      (cg : Continuous G) (low : ∀ x,c≤ρ x) (bg : ∀ x,|G x|≤B) (lg : ∀ x y,|G x-G y|≤Q*|x-y|)
      (lr : ∀ x y,|ρ x-ρ y|≤P*|x-y|) (edge : F (π/2)=F a+(d:ℝ)*(π/N))
      (lab : ∀ i,F (q i)=F a+((i.val:ℝ)+1/2)*(π/N)) (zero : ∀ i,(-z i)*ρ (q i)=G (q i)) :
      |signedMoment N q z k θ+waveIntegral G a k θ|≤D*π/N := by
    have T := tangent_quadrature width hc hB hP hQ (by positivity : 0≤2*(k:ℝ)) F ρ G W der cr cg cW low bg
      (fun _ => abs_cos_le_one _) lg lr lip edge q (fun i => -z i) lab zero
    have scale := div_le_div_of_nonneg_right T pi_pos.le
    unfold signedMoment waveIntegral
    rw [right]
    simp only [neg_mul,Finset.sum_neg_distrib,mul_neg,sub_neg_eq_add] at scale
    have eq (b d : ℝ) : b/N+d/π=(d+π/N*b)/π := by field_simp [pi_ne_zero,show N≠0 by dsimp [N]; positivity]; ring
    rw [eq,abs_div,abs_of_pos pi_pos]
    have comm : (∫ x in a..π/2,G x*W x)=∫ x in a..π/2,W x*G x :=
      intervalIntegral.integral_congr (fun x _ => mul_comm _ _)
    rw [comm] at scale
    apply scale.trans_eq
    change D*(π/N)*(π/2-a)/π=D*π/N
    rw [show π/2-a=π by dsimp only [a]; ring,mul_div_cancel_right₀ _ pi_ne_zero]; ring
  have sq := pow_lt_one₀ hr h1 (by decide : 2≠0)
  have kr {d : ℕ} (q z : Fin d → ℝ) := kernelRow_continuous N hr h1 q z
  have ks {d : ℕ} (q z : Fin d → ℝ) := kernelRow_continuous N (sq_nonneg r) sq q z
  have cx := counting_continuous hr h1 w
  have labels := counts_labels hm symm eqs
  have ends := counts_endpoints hm r symm
  have first := H (countFirst r w) (derivativeFirst r w) (jacobianField r w h).1 w.1 h.1
    (fun x => (count_derivatives hm hr h1 w x).1) cx.1 ((ks w.1 h.1).sub (kr w.2 h.2))
    (fun x => (lo x).1) (fun x => (bH x).1) (fun x y => (lH x y).1) (fun x y => (lρ x y).1)
    (by dsimp [a,N]; rw [ends.1,ends.2.1]; push_cast; field_simp [mp.ne']; ring) labels.1
    (fun i => by have e := congrArg (fun v : Roots m => v.1 i) null; change _*_+_=0 at e; linarith)
  have second := H (countSecond r w) (derivativeSecond r w) (jacobianField r w h).2 w.2 h.2
    (fun x => (count_derivatives hm hr h1 w x).2) cx.2 ((ks w.2 h.2).sub (kr w.1 h.1))
    (fun x => (lo x).2) (fun x => (bH x).2) (fun x y => (lH x y).2) (fun x y => (lρ x y).2)
    (by dsimp [a,N]; rw [ends.2.2.1,ends.2.2.2]; field_simp [mp.ne']; ring) labels.2
    (fun i => by have e := congrArg (fun v : Roots m => v.2 i) null; change _*_+_=0 at e; linarith)
  rw [jacobianField,waveIntegral_sub (ks w.1 h.1) (kr w.2 h.2)] at first
  rw [jacobianField,waveIntegral_sub (ks w.2 h.2) (kr w.1 h.1)] at second
  simp only [weighted_kernel_mode N hr h1,weighted_kernel_mode N (sq_nonneg r) sq,pow_right_comm r 2 k] at first second
  apply mode_stability (pow_nonneg hr k)
  · convert first using 2; ring
  · convert second using 2; ring

end Baxter.XYZ.Honeycomb.Bethe
