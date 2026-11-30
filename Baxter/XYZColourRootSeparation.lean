/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZColourRootLabels
import Baxter.XYZColourRootProduct

noncomputable section
namespace Baxter.XYZ.Honeycomb.Bethe
open Real

private theorem circle_congruence {a b : ℝ} (h : circleValue a=circleValue b) :
    ∃ k : ℤ,a=b+k*π := by
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have e := congrArg Complex.im hk
  simp [Complex.mul_im,Complex.mul_re] at e
  exact ⟨k,by linarith⟩

private theorem translated_count (F : ℝ → ℝ) (D : ℝ) (h : ∀ t,F (t+π)=F t+D)
    (t : ℝ) (k : ℤ) : F (t+k*π)=F t+k*D := by
  have p : Function.Periodic (fun t => π*F t-t*D) π := by
    intro a
    change π*F (a+π)-(a+π)*D=π*F a-a*D
    rw [h]; ring
  have e := p.int_mul k t
  change π*F (t+k*π)-(t+k*π)*D=π*F t-t*D at e
  apply mul_left_cancel₀ pi_ne_zero
  linarith only [e,show (t+(k:ℝ)*π)*D=t*D+π*(k*D) by ring,
    show π*(F t+(k:ℝ)*D)=π*F t+π*(k*D) by ring]

private theorem labelled_circle_injective {d : ℕ} (F : ℝ → ℝ) (roots : Fin d → ℝ)
    (a δ : ℝ) (pos : 0<δ) (shift : ∀ t,F (t+π)=F t+d*δ)
    (label : ∀ i,F (roots i)=a+((i.val:ℝ)+1/2)*δ) :
    Function.Injective (circleValue ∘ roots) := by
  intro i j hij
  obtain ⟨k,hk⟩ := circle_congruence hij
  have e := translated_count F (d*δ) shift (roots j) k
  rw [←hk,label,label] at e
  have diff : (i.val:ℝ)-j.val=(k:ℝ)*d := by
    apply mul_right_cancel₀ pos.ne'
    linarith only [e,show ((i.val:ℝ)-j.val)*δ=((i.val:ℝ)+1/2)*δ-((j.val:ℝ)+1/2)*δ by ring,
      show ((k:ℝ)*d)*δ=(k:ℝ)*(d*δ) by ring]
  have z : (i.val:ℤ)-j.val=k*d := by exact_mod_cast diff
  have mod : (i.val:ℤ) % d=(j.val:ℤ) % d := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,z,Int.mul_emod_left]
  have ip : (i.val:ℤ)<d := by exact_mod_cast i.isLt
  have jp : (j.val:ℤ)<d := by exact_mod_cast j.isLt
  rw [Int.emod_eq_of_lt (by positivity) ip,Int.emod_eq_of_lt (by positivity) jp] at mod
  exact Fin.ext (by exact_mod_cast mod)

/-- Distinct logarithmic labels give distinct points of the spectral circle
at both nesting levels. The statement holds at any reflected real solution. -/
theorem equations_circle_injective {m : ℕ} (hm : 0<m) {r : ℝ} {w : Roots m}
    (hw : reflectRoots w=w) (eqs : RealRootEquations r w) :
    Function.Injective (circleValue ∘ w.1) ∧ Function.Injective (circleValue ∘ w.2) := by
  let δ := π/(3*(m:ℝ))
  have mp : 0<(m:ℝ) := by exact_mod_cast hm
  have δp : 0<δ := div_pos pi_pos (by positivity)
  have labels := counts_labels hm hw eqs
  constructor
  · apply labelled_circle_injective _ _ _ δ δp _ labels.1
    intro t
    rw [(counts_period hm r w t).1]
    congr 1
    dsimp [δ]; push_cast; field_simp
  · apply labelled_circle_injective _ _ _ δ δp _ labels.2
    intro t
    rw [(counts_period hm r w t).2]
    congr 1
    dsimp [δ]; field_simp

/-- The even second-level population excludes the pole of the physical
two-term root product without a lower bound on the root spacing. -/
theorem equations_rootProduct_regular {n : ℕ} (hn : 0<n) {r : ℝ} {w : Roots (2*n)}
    (hw : reflectRoots w=w) (eqs : RealRootEquations r w) (i : Fin (2*n)) :
    circleValue (w.2 i)≠1 := by
  intro h
  have reflected : -(w.2 i.rev)=w.2 i := congrArg (fun t : Roots (2*n) => t.2 i) hw
  have hi : circleValue (w.2 i.rev)=circleValue (w.2 i) := by
    have a : w.2 i.rev= -(w.2 i) := by linarith
    rw [a, circleValue,show 2*((-(w.2 i):ℝ):ℂ)*Complex.I= -(2*((w.2 i:ℝ):ℂ)*Complex.I) by push_cast; ring,
      Complex.exp_neg]
    change (circleValue (w.2 i))⁻¹=circleValue (w.2 i)
    simp [h]
  have same := (equations_circle_injective (by omega) hw eqs).2 hi
  have idx := congrArg Fin.val same
  change 2*n-(i.val+1)=i.val at idx
  have bounds := i.isLt
  omega

end Baxter.XYZ.Honeycomb.Bethe

