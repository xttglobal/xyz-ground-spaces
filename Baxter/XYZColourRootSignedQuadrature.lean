/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootCounting
import Baxter.XYZColourRootFourier

/-! Equal-mass quadrature of tangent vectors for the finite Jacobian,
including the constant Fourier mode. -/
noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real MeasureTheory Set

theorem ratio_wave_variation (ρ H W : ℝ → ℝ) {x y c B P Q K : ℝ}
    (hc : 0<c) (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q)
    (hx : c≤ρ x) (hy : c≤ρ y) (hH : |H y|≤B) (wx : |W x|≤1)
    (q : |H x-H y|≤Q*|x-y|) (p : |ρ x-ρ y|≤P*|x-y|) (w : |W x-W y|≤K*|x-y|) :
    |H x/ρ x*W x-H y/ρ y*W y|≤(Q/c+B*P/c^2+B/c*K)*|x-y| := by
  have xp := hc.trans_le hx
  have yp := hc.trans_le hy
  have ratio : |H x/ρ x-H y/ρ y|≤(Q/c+B*P/c^2)*|x-y| := by
    have eq : H x/ρ x-H y/ρ y=(H x-H y)/ρ x+H y*(ρ y-ρ x)/(ρ x*ρ y) := by field_simp [xp.ne',yp.ne']; ring
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_div,abs_mul,abs_mul,abs_of_pos xp,abs_of_pos yp,abs_sub_comm (ρ y)]
    calc
      _≤(Q*|x-y|)/c+B*(P*|x-y|)/(c*c) := by
        apply add_le_add
        · exact div_le_div₀ (by positivity) q hc hx
        · exact div_le_div₀ (by positivity) (mul_le_mul hH p (abs_nonneg _) hB) (mul_pos hc hc)
            (mul_le_mul hx hy hc.le xp.le)
      _=_ := by ring
  have e : H x/ρ x*W x-H y/ρ y*W y=(H x/ρ x-H y/ρ y)*W x+H y/ρ y*(W x-W y) := by ring
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_div,abs_of_pos yp]
  calc
    _≤((Q/c+B*P/c^2)*|x-y|)*1+(B/c)*(K*|x-y|) := by
      apply add_le_add
      · exact mul_le_mul ratio wx (abs_nonneg _) (by positivity)
      · exact mul_le_mul (div_le_div₀ hB hH hc hy) w (abs_nonneg _) (by positivity)
    _=_ := by ring

theorem tangent_quadrature {d : ℕ} {a b δ c B P Q K : ℝ} (hδ : 0<δ) (hc : 0<c)
    (hB : 0≤B) (hP : 0≤P) (hQ : 0≤Q) (hK : 0≤K) (F ρ H W : ℝ → ℝ)
    (der : ∀ x,HasDerivAt F (ρ x) x) (cρ : Continuous ρ) (cH : Continuous H) (cW : Continuous W)
    (lo : ∀ x,c≤ρ x) (bH : ∀ x,|H x|≤B) (bW : ∀ x,|W x|≤1)
    (lH : ∀ x y,|H x-H y|≤Q*|x-y|) (lρ : ∀ x y,|ρ x-ρ y|≤P*|x-y|) (lW : ∀ x y,|W x-W y|≤K*|x-y|)
    (endpoint : F b=F a+(d:ℝ)*δ) (roots tangent : Fin d → ℝ)
    (lab : ∀ i,F (roots i)=F a+((i.val:ℝ)+1/2)*δ)
    (eqs : ∀ i,tangent i*ρ (roots i)=H (roots i)) :
    |(∫ x in a..b,H x*W x)-δ*(∑ i,tangent i*W (roots i))|≤(Q/c+B*P/c^2+B/c*K)*δ*(b-a) := by
  let G := fun x => H x/ρ x*W x
  have nz x := (hc.trans_le (lo x)).ne'
  have cg : Continuous G := (cH.div cρ nz).mul cW
  have strict := strictMono_of_deriv_pos (fun x => (der x).deriv.symm ▸ hc.trans_le (lo x))
  have t := counting_quadrature hδ (by positivity : 0≤Q/c+B*P/c^2+B/c*K) F ρ G der strict cρ cg
    (fun x _ => (hc.trans_le (lo x)).le) endpoint roots lab
    (fun x _ y _ => ratio_wave_variation ρ H W hc hB hP hQ (lo x) (lo y) (bH y) (bW x) (lH x y) (lρ x y) (lW x y))
  have point (x : ℝ) : G x*ρ x=H x*W x := by dsimp [G]; field_simp [nz x]
  have node (i : Fin d) : G (roots i)=tangent i*W (roots i) := by dsimp [G]; rw [←eqs i,mul_div_cancel_right₀ _ (nz _)]
  simpa only [point,node] using t

end Baxter.XYZ.Honeycomb.Bethe
