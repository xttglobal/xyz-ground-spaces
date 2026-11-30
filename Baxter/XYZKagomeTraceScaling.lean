/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeSubsetResidue
import Baxter.XYZKagomeCechColumnDual
import Baxter.XYZKagomeWedgeTrace

/-! Perfectness of every signed complementary exterior summand of the
Laurent pairing, including its Čech parity power. -/
noncomputable section
namespace Baxter.XYZ.Cech

variable {n : ℕ}

abbrev scaleBlock (C : SquareZero) (a : ℂ) : SquareZero where
  V := C.V
  d := a • C.d
  square v := by change a • C.d (a • C.d v)=0; rw [map_smul,C.square,smul_zero,smul_zero]

private def scaleChain {C E : SquareZero} (f : Chain C E) (a : ℂ) :
    Chain (scaleBlock C a) (scaleBlock E a) where
  linear := f.linear
  commutes x := by change a • E.d (f.linear x)=f.linear (a • C.d x); rw [f.commutes,map_smul]

private theorem scale_complete {C E : SquareZero} (f : Chain C E) (hf : f.complete) {a : ℂ} (ha : a≠0) :
    (scaleChain f a).complete := by
  intro x y hx hy
  change C.V at x
  change E.V at y
  change a • C.d x=0 at hx
  change f.linear x=a • E.d y at hy
  obtain ⟨s,t,hs,ht⟩ := hf x (a • y) ((smul_eq_zero.mp hx).resolve_left ha) (hy.trans (map_smul _ _ _).symm)
  refine ⟨a⁻¹ • s,(a⁻¹*a⁻¹) • t,?_,?_⟩
  · change a • C.d (a⁻¹ • s)=x
    rw [map_smul,hs,smul_smul,mul_inv_cancel₀ ha,one_smul]
  · change f.linear (a⁻¹ • s)+a • E.d ((a⁻¹*a⁻¹) • t)=y
    rw [map_smul,map_smul,smul_smul,←mul_assoc,mul_inv_cancel₀ ha,one_mul,←smul_add,ht,smul_smul,inv_mul_cancel₀ ha,one_smul]

private theorem sign_apply_d (C : DifferentialBlock) (m : ℕ) (x : C.space) :
    (C.sign^m) (C.traceFold.d x)=(-1:ℂ)^m • C.traceFold.d ((C.sign^m) x) := by
  change (C.sign^m) (C.sign (C.D x))=(-1:ℂ)^m • C.sign (C.D ((C.sign^m) x))
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ' (-1:ℂ),Module.End.mul_apply,ih,map_smul,mul_smul,neg_one_smul]
    change (-1:ℂ)^m • C.sign (C.sign (C.D ((C.sign^m) x)))=
      -((-1:ℂ)^m • C.sign (C.D (C.sign ((C.sign^m) x))))
    have h := congrArg Neg.neg (C.anti ((C.sign^m) x))
    rw [neg_neg] at h
    rw [←h,map_neg,smul_neg,neg_neg]

private theorem sign_bijective (C : DifferentialBlock) (m : ℕ) : Function.Bijective (C.sign^m) := by
  have h : Function.Bijective C.sign := ⟨fun x y h => (C.invol x).symm.trans ((congrArg C.sign h).trans (C.invol y)),
    fun x => ⟨C.sign x,C.invol x⟩⟩
  induction m with
  | zero => exact Function.bijective_id
  | succ m ih => rw [pow_succ']; exact h.comp ih

private def parityTwist (C : DifferentialBlock) (m : ℕ) :
    Chain C.traceFold (scaleBlock C.traceFold ((-1:ℂ)^m)) where
  linear := C.sign^m
  commutes x := (sign_apply_d C m x).symm

private def tracePhysical (d q : LaurentIndex n) (h : q=negativeTwist d) :
    Chain (laurentColumn d).traceFold (laurentColumn q).fold.dual where
  linear := spinColumnPair d q h
  commutes x := by
    apply LinearMap.ext
    intro w
    let C := laurentColumn d
    change spinColumnPair d q h x ((laurentColumn q).D w)=spinColumnPair d q h (C.sign (C.D x)) w
    rw [C.anti,map_neg,LinearMap.neg_apply]
    have st := spinColumnPair_stokes d q h (C.sign x) w
    rw [C.invol] at st
    exact eq_neg_of_add_eq_zero_right st

private theorem tracePhysical_complete (d q : LaurentIndex n) (h : q=negativeTwist d) : (tracePhysical d q h).complete := by
  subst q
  let E := residueReindex d
  intro x y hx hy
  let y' := y.comp E.symm.toLinearMap
  have eq : (columnDualChain d).linear x=(dualColumn d).fold.dual.d y' := by
    apply LinearMap.ext
    intro w
    have H := LinearMap.congr_fun hy (E.symm w)
    change columnResidue d x (E (E.symm w))=y ((laurentColumn _).D (E.symm w)) at H
    have tr := (residueChartMap d).chain (E.symm w)
    change (dualColumn d).D (E (E.symm w))=E ((laurentColumn _).D (E.symm w)) at tr
    rw [E.apply_symm_apply] at tr H
    change columnResidue d x w=y (E.symm ((dualColumn d).D w))
    rw [tr,E.symm_apply_apply]; exact H
  obtain ⟨a,b,ha,hb⟩ := columnDualChain_complete d x y' hx eq
  refine ⟨a,b.comp E.toLinearMap,ha,?_⟩
  apply LinearMap.ext
  intro w
  have H := LinearMap.congr_fun hb (E w)
  change columnResidue d a (E w)+b ((dualColumn d).D (E w))=y (E.symm (E w)) at H
  rw [E.symm_apply_apply,show (dualColumn d).D (E w)=E ((laurentColumn _).D w) from (residueChartMap d).chain w] at H
  exact H

private def unitScale (C : SquareZero) (u : ℂ) : Chain C C where
  linear := u • LinearMap.id
  commutes x := map_smul C.d u x

private theorem unitScale_complete (C : SquareZero) (u : ℂ) (hu : u≠0) : (unitScale C u).complete := by
  apply Chain.complete_of_bijective
  exact ⟨fun x y h => (smul_right_injective _ hu) h,fun x => ⟨u⁻¹ • x,by
    change u • (u⁻¹ • x)=x; rw [smul_smul,mul_inv_cancel₀ hu,one_smul]⟩⟩

def orientedColumn (d q : LaurentIndex n) (h : q=negativeTwist d) (m : ℕ) (r : ℂ) :
    Chain (laurentColumn d).traceFold (scaleBlock (laurentColumn q).fold.dual ((-1:ℂ)^m)) :=
  ((parityTwist (laurentColumn d) m).thenMap (scaleChain (tracePhysical d q h) ((-1:ℂ)^m))).thenMap (unitScale _ r)

theorem orientedColumn_complete (d q : LaurentIndex n) (h : q=negativeTwist d) (m : ℕ) (r : ℂ) (hr : r≠0) :
    (orientedColumn d q h m r).complete := by
  apply Chain.complete_comp _ _ _ (unitScale_complete _ r hr)
  apply Chain.complete_comp _ _ (Chain.complete_of_bijective _ (sign_bijective _ m))
  exact scale_complete _ (tracePhysical_complete d q h) (pow_ne_zero _ (by norm_num))

theorem orientedColumn_apply (d q : LaurentIndex n) (h : q=negativeTwist d) (m : ℕ) (r : ℂ)
    (x : (laurentColumn d).space) (y : (laurentColumn q).space) :
    (orientedColumn d q h m r).linear x y=r*spinColumnPair d q h (((laurentColumn d).sign^m) x) y := rfl

end Baxter.XYZ.Cech
