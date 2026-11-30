/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZFace
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Baxter.XYZ

/-- On the real fully anisotropic locus, sort the physical axes and recover both
the positive original energy scale and the unique normalized coupling in (0,1). -/
theorem physical_exchange_parameters (J : Fin 3 → ℝ) (hn : ∀ i, J i ≠ 0)
    (hd : Function.Injective J)
    (he : J 0*J 1+J 1*J 2+J 2*J 0=0) (hs : 0<J 0+J 1+J 2) :
    ∃ (p : Equiv.Perm (Fin 3)) (g z : ℝ), 0<g ∧ 0<z ∧ z<1 ∧
      J (p 0) = g*(1+z) ∧ J (p 1) = g*(1-z) ∧ J (p 2) = g*((z^2-1)/2) := by
  let p := Tuple.sort (fun i => -J i)
  let a := J (p 0)
  let b := J (p 1)
  let c := J (p 2)
  have hp := Tuple.monotone_sort (fun i => -J i)
  have hab : b < a := lt_of_le_of_ne (neg_le_neg_iff.mp (hp (by decide : (0:Fin 3) ≤ 1)))
    (fun h => (by decide : (1:Fin 3) ≠ 0) (p.injective (hd h)))
  have hbc : c < b := lt_of_le_of_ne (neg_le_neg_iff.mp (hp (by decide : (1:Fin 3) ≤ 2)))
    (fun h => (by decide : (2:Fin 3) ≠ 1) (p.injective (hd h)))
  have h1 : a+b+c = J 0+J 1+J 2 := by
    simpa [Fin.sum_univ_three,add_assoc,a,b,c] using Equiv.sum_comp p J
  have h2 : a^2+b^2+c^2=(J 0)^2+(J 1)^2+(J 2)^2 := by
    simpa [Fin.sum_univ_three,add_assoc,a,b,c] using Equiv.sum_comp p (fun i => (J i)^2)
  have H : a*b+b*c+c*a=0 := by
    have hh := congrArg (fun t : ℝ => t^2) h1
    nlinarith
  have ht : 0<a+b+c := h1.symm ▸ hs
  have hsum : 0<b+c := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le h,sq_nonneg (b+c),sq_pos_of_ne_zero (hn (p 1)),
      sq_nonneg c]
  have hb : 0<b := by linarith
  have ha : 0<a := hb.trans hab
  have hden : a+b ≠ 0 := by positivity
  refine ⟨p,(a+b)/2,(a-b)/(a+b),by positivity,div_pos (sub_pos.mpr hab) (by positivity),?_,?_,?_,?_⟩
  · exact (div_lt_one (by positivity)).mpr (by linarith)
  · change a = _
    field_simp
    ring
  · change b = _
    field_simp
    ring
  · change c = _
    field_simp
    nlinarith [congrArg (fun q : ℝ => q*(a+b)) H]

end Baxter.XYZ
