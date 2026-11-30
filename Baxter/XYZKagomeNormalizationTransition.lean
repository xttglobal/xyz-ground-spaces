/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeComponentIdeal
import Baxter.XYZKagomeComponentSections
import Baxter.XYZKagomePhysicalCup
import Mathlib.RingTheory.Localization.Ideal

noncomputable section
open scoped Classical
namespace Baxter.XYZ.Collision
open Honeycomb MvPolynomial

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {x y : ℕ} [NeZero x] [NeZero y]

omit [Algebra ℂ R] in
private theorem reciprocal_equations (z : R) (a v : Fin 3 → R)
    (h : ∀ j,v j*a j=1) (hg : firstRow z a=0 ∧ secondRow z a=0) :
    firstRow z v=0 ∧ secondRow z v=0 := by
  let m := v 0*v 1*v 2
  have tr (p q : Fin 3 → R) :
      (p 0*p 1*p 2)*secondRow z q =
      (p 0*q 0)*p 1*p 2+(p 1*q 1)*p 2*p 0+(p 2*q 2)*p 0*p 1+
        z*(p 0*q 0)*(p 1*q 1)*(p 2*q 2) := by unfold secondRow; ring
  have tr' : m*firstRow z a=
      z*m+(v 0*a 0)*(v 1*a 1)*v 2+(v 1*a 1)*(v 2*a 2)*v 0+(v 2*a 2)*(v 0*a 0)*v 1 := by
    unfold m firstRow; ring
  have f := tr v a
  rw [hg.2,mul_zero,h,h,h] at f
  rw [hg.1,mul_zero,h,h,h] at tr'
  constructor
  · unfold firstRow; linear_combination -f
  · unfold secondRow m at *; linear_combination -tr'

def rootDenominator (t : Edge x y → R) : R :=
  let v := t ∘ honeycombFace (0,false)
  v 0^(x*y)*v 1^(x*y)*v 2^(x*y)

omit [Algebra ℂ R] in
private theorem pow_inverse {a b : R} (h : a*b=1) {d m : ℕ} (hm : d ≤ m) :
    a^m*b^d=a^(m-d) := by
  conv_lhs => arg 1; rw [←Nat.sub_add_cancel hm,pow_add]
  rw [mul_assoc,←mul_pow,h,one_pow,mul_one]

omit [NeZero x] [NeZero y] in
theorem componentSection_transition {z : ℝ} (l : Module.Dual ℂ (affineSpan z (x*y)))
    (t v : Edge x y → R) (hv : ∀ e,t e*v e=1) :
    aeval t (componentSection true l)=rootDenominator t * aeval v (componentSection false l) := by
  classical
  simp only [componentSection,map_sum,map_mul,map_pow,aeval_X,aeval_C,ite_true,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  let e (i : Fin 3) : Edge x y := honeycombFace (0,false) i
  have H (i : Fin 3) (k : Fin (x*y+1)) : t (e i)^(x*y)*v (e i)^k.val=t (e i)^(x*y-k.val) :=
    pow_inverse (hv _) (by omega)
  dsimp only [rootDenominator,Function.comp_apply]
  rw [←H 0 j.1,←H 1 j.2.1,←H 2 j.2.2]
  simp only [Bool.false_eq_true,if_false]
  dsimp only [e]
  ring

omit [NeZero x] [NeZero y] in
/-- Inverting the edge coordinates preserves the full component ideal. -/
theorem reciprocal_component {z : ℂ} (c : Pinned x y) (t v : Edge x y → R)
    (hv : ∀ e,v e*t e=1) (physical : componentIdeal z true c ≤ RingHom.ker (aeval t).toRingHom) :
    componentIdeal z false c ≤ RingHom.ker (aeval v).toRingHom := by
  obtain ⟨rows,he⟩ := (component_equations z true c t).mp physical
  apply (component_equations z false c v).mpr
  constructor
  · exact fun u => reciprocal_equations _ _ _ (fun i => hv _) (rows u)
  · intro e
    let d : Edge x y := honeycombFace (0,false) (c.val.val e)
    have h : t e=t d := he e
    have first : v e*t d=1 := h ▸ hv e
    exact (IsUnit.of_mul_eq_one (v d) ((mul_comm (t d) (v d)).trans (hv d))).mul_left_inj.mp (first.trans (hv d).symm)

private theorem finiteMap_toRingHom :
    (finiteMap x y).toRingHom = algebraMap (ChartRing x y) (SpinOverlap x y) := by
  change (finiteMap x y).toRingHom =
    (IsScalarTower.toAlgHom ℂ (ChartRing x y) (SpinOverlap x y)).toRingHom
  apply congrArg AlgHom.toRingHom
  apply MvPolynomial.algHom_ext
  intro i
  exact MvPolynomial.aeval_X _ _

private theorem localization_components {ι : Type*} [Fintype ι] (I : ι → Ideal (ChartRing x y)) :
    (⨅ i,I i).map (finiteMap x y).toRingHom = ⨅ i,(I i).map (finiteMap x y).toRingHom := by
  rw [finiteMap_toRingHom]
  let H := IsLocalization.mapFrameHom (Submonoid.powers (chartDenominator x y)) (SpinOverlap x y)
  change H (⨅ i,I i) = ⨅ i,H (I i)
  rw [← Finset.inf_univ_eq_iInf,map_finset_inf,Finset.inf_univ_eq_iInf]
  rfl

private theorem product_on_component {R : Type*} [CommRing R] (c : Pinned x y)
    (v : Edge x y → R) (h : ∀ e, v e = v (honeycombFace (0,false) (c.val.val e))) :
    ∏ e,v e = rootDenominator v := by
  let a (j : Fin 3) := v (honeycombFace (0,false) j)
  calc
    _ = ∏ e,a (c.val.val e) := Finset.prod_congr rfl fun e _ => h e
    _ = ∏ j, ∏ e ∈ (colourSites c.val.val j),a j :=
      (Finset.prod_fiberwise' Finset.univ c.val.val a).symm
    _ = ∏ j,a j^(x*y) := by simp only [Finset.prod_const,colour_class_card]
    _ = _ := Fin.prod_univ_three _

/-- Polynomial representatives on the finite and reciprocal charts differ by
an element of the localized component intersection after the spin-line transition.
Localization preserves the finite intersection of component ideals, and the
transition monomial has one factor for each physical edge. -/
theorem chart_lifts_component_overlap {z : ℝ} (l : Normalized x y z)
    (f g : ChartRing x y)
    (hf : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) f =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) false c) (componentSection false (l c)))
    (hg : ∀ c : Pinned x y, Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) g =
      Ideal.Quotient.mk (componentIdeal (z:ℂ) true c) (componentSection true (l c))) :
    (∏ e,overlapX x y e)*reciprocalMap x y g - finiteMap x y f ∈
      (⨅ c : Pinned x y,componentIdeal (z:ℂ) false c).map (finiteMap x y).toRingHom := by
  classical
  rw [localization_components]
  apply Ideal.mem_iInf.mpr
  intro c
  let J := (componentIdeal (z:ℂ) false c).map (finiteMap x y).toRingHom
  let q := Ideal.Quotient.mkₐ ℂ J
  let U (e : Edge x y) := q (overlapX x y e)
  let V (e : Edge x y) := q (inverseX x y e)
  have hv (e : Edge x y) : V e*U e=1 := by
    change q (inverseX x y e)*q (overlapX x y e)=1
    rw [←map_mul,inverseX_mul,map_one]
  have finite (p : ChartRing x y) : q (finiteMap x y p) = aeval U p :=
    MvPolynomial.comp_aeval_apply (overlapX x y) q p
  have reciprocal (p : ChartRing x y) : q (reciprocalMap x y p) = aeval V p :=
    MvPolynomial.comp_aeval_apply (inverseX x y) q p
  have u : componentIdeal (z:ℂ) false c ≤ RingHom.ker (aeval U).toRingHom := by
    intro p hp
    apply RingHom.mem_ker.mpr
    change aeval U p=0
    rw [← finite]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hp)
  have eqU := (component_equations (z:ℂ) false c U).mp u
  have v := reciprocal_component c U V hv ((component_equations (z:ℂ) true c U).mpr eqU)
  have eqV := (component_equations (z:ℂ) false c V).mp v
  have v' := (component_equations (z:ℂ) true c V).mpr eqV
  have uval : aeval U f = aeval U (componentSection false (l c)) := by
    have h : aeval U (f-componentSection false (l c))=0 := u (Ideal.Quotient.eq.mp (hf c))
    simpa only [map_sub,sub_eq_zero] using h
  have vval : aeval V g = aeval V (componentSection true (l c)) := by
    have h : aeval V (g-componentSection true (l c))=0 := v' (Ideal.Quotient.eq.mp (hg c))
    simpa only [map_sub,sub_eq_zero] using h
  have inv : (∏ e,U e)*rootDenominator V=1 := by
    rw [← product_on_component c V eqV.2,← Finset.prod_mul_distrib]
    simp only [fun e => (mul_comm (U e) (V e)).trans (hv e),Finset.prod_const_one]
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q ((∏ e,overlapX x y e)*reciprocalMap x y g - finiteMap x y f) = 0
  rw [map_sub,map_mul,map_prod,sub_eq_zero,reciprocal,finite,uval,vval,
    componentSection_transition (l c) V U hv]
  change (∏ e,U e) * (rootDenominator V * _) = _
  rw [←mul_assoc,inv,one_mul]

end Baxter.XYZ.Collision
