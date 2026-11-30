/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootGaudinBounds
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

def kernelMax (R : ℝ) := 1+2*R/(1-R)
def kernelLip (R : ℝ) := 4*R/(1-R)^2

theorem physical_field_bounds {m : ℕ} (hm : 0<m) {r R : ℝ} (hr : 0≤r) (hb : r≤R) (hR : R<1)
    (w h : Roots m) (unit : ‖h‖≤1) (x y : ℝ) :
    (|(jacobianField r w h).1 x|≤kernelMax R ∧ |(jacobianField r w h).2 x|≤kernelMax R) ∧
    (|(jacobianField r w h).1 x-(jacobianField r w h).1 y|≤kernelLip R*|x-y| ∧
      |(jacobianField r w h).2 x-(jacobianField r w h).2 y|≤kernelLip R*|x-y|) ∧
    (|derivativeFirst r w x-derivativeFirst r w y|≤(2*kernelLip R)*|x-y| ∧
      |derivativeSecond r w x-derivativeSecond r w y|≤(2*kernelLip R)*|x-y|) := by
  let N := 3*(m:ℝ)
  let L := kernelLip R*|x-y|
  have mpos : 0<(m:ℝ) := by exact_mod_cast hm
  have npos : 0<N := by dsimp [N]; positivity
  have sq : r^2≤R := (pow_le_of_le_one hr (hb.trans hR.le) (by norm_num : 2≠0)).trans hb
  have sz {d : ℕ} (q z : Fin d → ℝ) (b : ∀ i,|z i|≤1) {s : ℝ} (hs : 0≤s) (hsR : s≤R) :
      |kernelRow N s q z x|≤((d:ℝ)/N)*kernelMax R ∧
      |kernelRow N s q z x-kernelRow N s q z y|≤((d:ℝ)/N)*L := by
    obtain ⟨a,t⟩ := signed_row_bounds npos hs hsR hR q z b x y
    exact ⟨a,by simpa only [L,kernelLip,mul_assoc] using t⟩
  have a : ((2*m:ℕ):ℝ)/N=2/3 := by dsimp [N]; push_cast; field_simp [mpos.ne']
  have b : (m:ℝ)/N=1/3 := by dsimp [N]; field_simp [mpos.ne']
  have tw z := (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ))).mp (norm_prod_le_iff.mp unit).1 z
  have on z := (pi_norm_le_iff_of_nonneg (by norm_num : 0≤(1:ℝ))).mp (norm_prod_le_iff.mp unit).2 z
  have p := sz w.1 h.1 tw (sq_nonneg r) sq
  have q := sz w.2 h.2 on hr hb
  have u := sz w.1 h.1 tw hr hb
  have v := sz w.2 h.2 on (sq_nonneg r) sq
  rw [a] at p u
  rw [b] at q v
  have two {p q : ℝ} {P Q : ℝ} (bP : |p|≤P) (bQ : |q|≤Q) : |p-q|≤P+Q := (abs_sub _ _).trans (add_le_add bP bQ)
  have starts : ‖(1:ℝ)‖≤1 := by norm_num
  have row {d} (q : Fin d → ℝ) {s : ℝ} (hs : 0≤s) (hsR : s≤R) :
      |(∑ i,phaseKernel s (x-q i))/N-(∑ i,phaseKernel s (y-q i))/N|≤(d:ℝ)/N*L := by
    simpa only [kernelRow,one_mul] using (sz q (fun _ => 1) (fun _ => starts) hs hsR).2
  have K := kernel_lipschitz hr hb hR x y
  change _≤L at K
  have p' := row w.1 (sq_nonneg r) sq
  have q' := row w.2 hr hb
  have u' := row w.1 hr hb
  have v' := row w.2 (sq_nonneg r) sq
  rw [a] at p' u'
  rw [b] at q' v'
  have Lpos : 0≤L := by dsimp [L,kernelLip]; have z := hr.trans hb; positivity
  have diff (p q u v : ℝ) : p-q-(u-v)=(p-u)-(q-v) := by ring
  have D (p q s u v t : ℝ) : p-q+s-(u-v+t)=(p-u)-(q-v)+(s-t) := by ring
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact (two p.1 q.1).trans_eq (by ring)
  · exact (two v.1 u.1).trans_eq (by ring)
  · change |_-_-(_-_)|≤L; rw [diff]; exact (two p.2 q.2).trans_eq (by ring)
  · change |_-_-(_-_)|≤L; rw [diff]; exact (two v.2 u.2).trans_eq (by ring)
  · unfold derivativeFirst; rw [D,mul_assoc]
    exact (abs_add_le _ _).trans (by linarith [two K p',q'])
  · unfold derivativeSecond; rw [diff,mul_assoc]
    exact (two u' v').trans (by linarith)

theorem gaudin_invertible_of_unit {m : ℕ} (f : Roots m →L[ℝ] Roots m)
    (H : ∀ h,f h=0 → ‖h‖=1 → False) : f.IsInvertible := by
  have ker (h : Roots m) (eq : f h=0) : h=0 := by
    by_contra neq
    have hn := norm_pos_iff.mpr neq
    have val : ‖(‖h‖⁻¹:ℝ) • h‖=1 := by rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
    exact H _ (by simp [map_smul,eq]) val
  have inj : Function.Injective f := by
    intro x y he
    exact sub_eq_zero.mp (ker (x-y) (by rw [map_sub,he,sub_self]))
  let iso := LinearEquiv.ofBijective f.toLinearMap ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨iso.toContinuousLinearEquiv,by apply ContinuousLinearMap.ext; intro x; rfl⟩

theorem large_gaudin_invertible {R c : ℝ} (hR0 : 0≤R) (hR : R<1) (hc : 0<c) :
    ∃ n₀ : ℕ,∀ m≥n₀,0<m → ∀ r,0≤r → r≤R → ∀ w : Roots m,
      reflectRoots w=w → RealRootEquations r w → (∀ x,c≤derivativeFirst r w x ∧ c≤derivativeSecond r w x) →
      DifferentiableAt ℝ (rootResidual r) w → (fderiv ℝ (rootResidual r) w).IsInvertible := by
  let B := kernelMax R
  let Q := kernelLip R
  let S := 4/3*π*(Q/c+B*(2*Q)/c^2+2*B/c)
  have bp : 0≤B := by dsimp [B,kernelMax]; positivity
  have qp : 0≤Q := by dsimp [Q,kernelLip]; positivity
  have sp : 0≤S := by dsimp [S]; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt (2*S*(1+4*R/(1-R)^2)/c)
  refine ⟨n,?_⟩
  intro m hmn hm r hr hb w symm eqs lo smooth
  apply gaudin_invertible_of_unit
  intro h null one
  have zero : gaudinApply r w h=0 := (rootResidual_fderiv_apply hm hr (hb.trans_lt hR) w h smooth).symm.trans null
  have arr := physical_field_bounds hm hr hb hR w h one.le
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have mom (k : ℕ) (θ : ℝ) := tangent_quadrature_modes hm hr (hb.trans_lt hR) symm eqs zero hc bp
    (show 0≤2*Q by positivity) qp lo (fun t => (arr t 0).1) (fun x y => (arr x y).2.1) (fun x y => (arr x y).2.2) k θ
  have bds (k : ℕ) (θ : ℝ) :
      |signedMoment (3*m) w.1 h.1 k θ|≤S*(1+k)/(3*m) ∧ |signedMoment (3*m) w.2 h.2 k θ|≤S*(1+k)/(3*m) := by
    have kk : (4/3)*( (Q/c+B*(2*Q)/c^2+B/c*(2*(k:ℝ)))*π/(3*m))≤S*(1+k)/(3*m) := by
      dsimp [S]
      have kz : 0≤(k:ℝ) := Nat.cast_nonneg _
      have c0 : 0≤Q/c+B*(2*Q)/c^2 := by positivity
      have c1 : 0≤2*B/c := by positivity
      calc
        _= ((4/3)*π/(3*m))*((Q/c+B*(2*Q)/c^2)+(2*B/c)*(k:ℝ)) := by ring
        _≤((4/3)*π/(3*m))*((Q/c+B*(2*Q)/c^2+2*B/c)*(1+(k:ℝ))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_nonneg c0 kz]
        _=_ := by ring
    exact ⟨(mom k θ).1.trans kk,(mom k θ).2.trans kk⟩
  have D := gaudin_sup_bound hm hr hb hR hc sp w h lo zero bds
  rw [one] at D
  have nm : (n:ℝ)≤m := by exact_mod_cast hmn
  have t := hn.trans_le nm
  have t' : 1≤2*S*(1+4*R/(1-R)^2)/c/(3*m) := by convert D using 1; ring
  exact (not_le_of_gt (by apply (div_lt_one (by positivity : 0<3*(m:ℝ))).mpr; linarith : 2*S*(1+4*R/(1-R)^2)/c/(3*m)<1)) t'

end Baxter.XYZ.Honeycomb.Bethe
