/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootTangentModes

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

theorem row_of_moment_bound {d : ℕ} {N r R S : ℝ} (hN : 0<N) (hr : 0≤r) (hb : r≤R) (hR : R<1) (hS : 0≤S)
    (q h : Fin d → ℝ) (bound : ∀ k θ,|signedMoment N q h k θ|≤S*(1+k)/N) (t : ℝ) :
    |kernelRow N r q h t|≤S/N*(1+4*R/(1-R)^2) := by
  have R0 := hr.trans hb
  have mz := bound 0 0
  simp only [signedMoment,testWave,Nat.cast_zero,Int.cast_zero,mul_zero,zero_mul,cos_zero,mul_one,add_zero] at mz
  have H := kernelRow_expansion N hr (hb.trans_lt hR) q h t
  have major := (linear_geometric (hr.trans hb) hR).mul_right (4*R*S/N)
  have B := tsum_of_norm_bounded major (f:=fun j : ℕ => 2*r^(j+1)*signedMoment N q h (j+1) (-2*((j:ℝ)+1)*t)) (by
    intro j
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤2*r^(j+1))]
    calc
      _≤2*R^(j+1)*(S*(1+((j+1:ℕ):ℝ))/N) := by
        apply mul_le_mul (by gcongr) (bound (j+1) _) (abs_nonneg _) (by positivity)
      _≤2*R^(j+1)*(S*(2*((j:ℝ)+1))/N) := by
        gcongr
        push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]
      _=_ := by rw [pow_succ]; ring)
  rw [H.tsum_eq,Real.norm_eq_abs] at B
  calc
    _≤|kernelRow N r q h t-(∑ i,h i)/N|+|(∑ i,h i)/N|  := by
      simpa only [sub_add_cancel] using abs_add_le (kernelRow N r q h t-(∑ i,h i)/N) ((∑ i,h i)/N)
    _≤1/(1-R)^2*(4*R*S/N)+S/N := add_le_add B mz
    _=_ := by ring

theorem gaudin_sup_bound {m : ℕ} (hm : 0<m) {r R c S : ℝ} (hr : 0≤r) (hb : r≤R) (hR : R<1)
    (hc : 0<c) (hS : 0≤S) (w h : Roots m) (lo : ∀ t,c≤derivativeFirst r w t ∧ c≤derivativeSecond r w t)
    (null : gaudinApply r w h=0)
    (bds : ∀ k θ,|signedMoment (3*m) w.1 h.1 k θ|≤S*(1+k)/(3*m) ∧ |signedMoment (3*m) w.2 h.2 k θ|≤S*(1+k)/(3*m)) :
    ‖h‖≤2*(S/(3*m)*(1+4*R/(1-R)^2))/c := by
  let T := S/(3*(m:ℝ))*(1+4*R/(1-R)^2)
  have mpos : 0<(m:ℝ) := by exact_mod_cast hm
  have np : 0<3*(m:ℝ) := by positivity
  have sq : r^2≤R := (pow_le_of_le_one hr (hb.trans hR.le) (by norm_num : 2≠0)).trans hb
  have kr {d : ℕ} (q z : Fin d → ℝ) (p : ∀ k θ,|signedMoment (3*m) q z k θ|≤S*(1+k)/(3*m)) :
      ∀ t,|kernelRow (3*m) r q z t|≤T ∧ |kernelRow (3*m) (r^2) q z t|≤T := fun t =>
    ⟨row_of_moment_bound np hr hb hR hS q z p t,row_of_moment_bound np (sq_nonneg r) sq hR hS q z p t⟩
  have p := kr w.1 h.1 (fun k θ => (bds k θ).1)
  have q := kr w.2 h.2 (fun k θ => (bds k θ).2)
  have H (t : ℝ) : |(jacobianField r w h).1 t|≤2*T ∧ |(jacobianField r w h).2 t|≤2*T := by
    constructor
    · exact (abs_sub _ _).trans (by linarith [(p t).2,(q t).1])
    · exact (abs_sub _ _).trans (by linarith [(q t).2,(p t).1])
  have Tp : 0≤2*T/c := by dsimp [T]; have z := hr.trans hb; positivity
  have go {d f x : ℝ} (hd : c≤d) (hf : |f|≤2*T) (eq : d*x+f=0) : |x|≤2*T/c := by
    have v : d*|x|=|f| := by rw [←abs_of_pos (hc.trans_le hd),←abs_mul,show d*x= -f by linarith,abs_neg]
    apply (le_div_iff₀ hc).mpr
    calc
      |x| * c≤d*|x| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
      _≤2*T := v.trans_le hf
  apply norm_prod_le_iff.mpr
  constructor <;> apply (pi_norm_le_iff_of_nonneg Tp).mpr <;> intro i
  · exact go (lo (w.1 i)).1 (H (w.1 i)).1 (congrArg (fun v : Roots m => v.1 i) null)
  · exact go (lo (w.2 i)).2 (H (w.2 i)).2 (congrArg (fun v : Roots m => v.2 i) null)

end Baxter.XYZ.Honeycomb.Bethe
