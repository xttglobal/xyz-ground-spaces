/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCollisionRestrictionKernel
import Baxter.XYZKagomeChartJets

/-! Reduction of the affine all-spin charts. Residue points determine
the regular or matching-collision case, and in both cases the
nilpotent tests factor through a reduced phase algebra. -/
noncomputable section
open MvPolynomial PowerSeries Baxter.XYZ.Honeycomb
namespace Baxter.XYZ.Collision

variable {x y : ℕ} [NeZero x] [NeZero y] [Fact (1<x)] [Fact (1<y)]

theorem repeatPerm (f : Fin 3 → ℂ) (h : ¬Function.Injective f) :
    ∃ π : Equiv.Perm (Fin 3), f (π 1)=f (π 2) := by
  by_cases h01 : f 0=f 1
  · exact ⟨Equiv.swap 0 2,by simpa [Equiv.swap_apply_def] using h01.symm⟩
  by_cases h02 : f 0=f 2
  · exact ⟨Equiv.swap 0 1,by simpa [Equiv.swap_apply_def] using h02⟩
  by_cases h12 : f 1=f 2
  · exact ⟨Equiv.refl _,h12⟩
  apply False.elim
  apply h
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h01 hij).elim | exact (h02 hij).elim | exact (h12 hij).elim | exact (h01 hij.symm).elim | exact (h02 hij.symm).elim | exact (h12 hij.symm).elim

private theorem repeated_arc {z : ℝ} (hz : 0<z) (h1 : z<1) {a b : ℂ}
    (hf : firstRow (z:ℂ) ![b,a,a]=0) (hg : secondRow (z:ℂ) ![b,a,a]=0) :
    ∃ p : Arc (z:ℂ) a, constantCoeff p.singleton=b := by
  change (z:ℂ)+b*a+a*a+a*b=0 at hf
  change b+a+a+(z:ℂ)*b*a*a=0 at hg
  have hneq : a≠0 := by rintro rfl; simp [show (z:ℂ)≠0 by exact_mod_cast hz.ne'] at hf
  have he : (z:ℂ)*a^4+((z:ℂ)^2-3)*a^2+z=0 := by linear_combination (1+(z:ℂ)*a^2)*hf-2*a*hg
  obtain ⟨v,_,hs,hr⟩ := four_repeated_slopes z hz h1
  obtain ⟨k,hk⟩ := (hr a).mp he
  obtain ⟨p⟩ := has_arc z hz h1 (v k) (hs k)
  let P : Arc (z:ℂ) a := hk.symm ▸ p
  refine ⟨P,?_⟩
  have h := congrArg (PowerSeries.constantCoeff (R:=ℂ)) P.first
  simp only [map_add,map_mul,map_sub,PowerSeries.constantCoeff_C,P.center_at_zero,PowerSeries.constantCoeff_X,add_zero,sub_zero,
    map_zero] at h
  apply mul_left_cancel₀ (show 2*a≠0 from mul_ne_zero (by norm_num) hneq)
  linear_combination h-hf

variable {R : Type*} [CommRing R] [Algebra ℂ R]

theorem chart_radical_vanish_on_jets (φ : R →ₐ[ℂ] ℂ) (units : ∀ r : R,φ r≠0 → IsUnit r)
    (nil : ∀ r : R,φ r=0 → IsNilpotent r) (z : ℝ) (hz : 0<z) (h1 : z<1)
    (t : Edge x y → R) (ht : VertexCondition (algebraMap ℂ R (z:ℂ)) t)
    (s : Bool) (P : ChartRing x y) (hP : P∈(chartFaceIdeal (z:ℂ) (fun _ => s)).radical) :
    aeval t P=0 := by
  have hsq : z^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
  have hz₁ : (z:ℂ)^2≠1 := by exact_mod_cast hsq.ne
  have res : VertexCondition (z:ℂ) (φ ∘ t) := by
    intro v
    constructor
    · simpa [firstRow] using congrArg φ (ht v).1
    · simpa [secondRow] using congrArg φ (ht v).2
  obtain ⟨c,f,hf⟩ := closedPoint_colours (z:ℂ) hz₁ (φ ∘ t) res
  by_cases hinj : Function.Injective f.atColour
  · exact regular_chart_radical_vanish φ units nil hz₁ c f hinj t ht hf s P hP
  obtain ⟨π,hπ⟩ := repeatPerm f.atColour hinj
  let b := f.atColour (π 0)
  let a := f.atColour (π 1)
  have he : f.atColour ∘ π = ![b,a,a] := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hπ.symm
  have F := (ordered_row_eq (z:ℂ) f.atColour π).1.trans f.F
  have G := (ordered_row_eq (z:ℂ) f.atColour π).2.trans f.G
  rw [he] at F G
  obtain ⟨p,hp⟩ := repeated_arc hz h1 F G
  let c' := relabel π.symm c
  let C : Fibre (matchingOf c') := ⟨c',rfl⟩
  apply collision_chart_radical_vanish φ units nil z hz h1 C p t ht _ s P hP
  intro e
  change φ (t e) = if π.symm (c.val e)=0 then constantCoeff p.singleton else a
  rw [show φ (t e)=f.atColour (c.val e) from hf e,hp]
  have H := congrFun he (π.symm (c.val e))
  simp only [Function.comp_apply,Equiv.apply_symm_apply] at H
  rw [H]
  generalize π.symm (c.val e)=j
  fin_cases j <;> rfl

/-- Both simultaneous affine charts of the physical zero scheme
are reduced on every supported honeycomb torus. -/
theorem physical_chart_radical (z : ℝ) (hz : 0<z) (h1 : z<1) (s : Bool) :
    (chartFaceIdeal (x:=x) (y:=y) (z:ℂ) (fun _ => s)).IsRadical := by
  let I := chartFaceIdeal (x:=x) (y:=y) (z:ℂ) (fun _ => s)
  apply Ideal.radical_eq_iff.mp
  apply le_antisymm _ Ideal.le_radical
  intro f hf
  change f∈I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply maximalPowers_detect
  intro P hP n
  let R := (ChartRing x y) ⧸ I
  obtain ⟨ρ,hρ⟩ := complex_point_of_maximal I P
  let A := R ⧸ P^(n+1)
  let q := (Ideal.Quotient.mkₐ ℂ (P^(n+1))).comp (Ideal.Quotient.mkₐ ℂ I)
  let φ : A →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ _ ρ (fun r hr => by
    change r∈RingHom.ker ρ.toRingHom
    rw [hρ]
    exact Ideal.pow_le_self (by omega) hr)
  have hunit (a : A) (ha : φ a≠0) : IsUnit a := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    apply Ideal.Quotient.isUnit_mk_pow_of_notMem
    rw [←hρ]
    exact ha
  have hnil (a : A) (ha : φ a=0) : IsNilpotent a := by
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective a
    have hr : r∈P := hρ ▸ (show r∈RingHom.ker ρ.toRingHom from ha)
    refine ⟨n+1,?_⟩
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hr _)
  let t : Edge x y → A := fun e => q (X e)
  have he : aeval t=q := by apply MvPolynomial.algHom_ext; intro e; rw [aeval_X]
  have ht : VertexCondition (algebraMap ℂ A (z:ℂ)) t := by
    apply (uniform_chart_ideal (z:ℂ) s t).mp
    intro r hr
    change aeval t r=0
    rw [he]
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk I r)=0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]
  have H := chart_radical_vanish_on_jets φ hunit hnil z hz h1 t ht s f hf
  rw [he] at H
  exact H

end Baxter.XYZ.Collision
