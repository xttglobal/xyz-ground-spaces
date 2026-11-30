/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechPerfect
import Baxter.XYZKagomeConeDual

/-! The Laurent cube residue yields a comparison with the full algebraic
dual. This chain-level formulation applies inside signed Koszul cones. -/
noncomputable section
namespace Baxter.XYZ.Cech

def DifferentialBlock.fold (C : DifferentialBlock) : SquareZero := ⟨C.space,C.D,C.square⟩

/-- Signing the source differential absorbs the Stokes sign in the
comparison to the algebraic transpose of the target differential. -/
def DifferentialBlock.traceFold (C : DifferentialBlock) : SquareZero where
  V := C.space
  d := C.sign.comp C.D
  square x := by
    change C.sign (C.D (C.sign (C.D x))) = 0
    have h : C.D (C.sign (C.D x))=0 := by
      simpa only [C.square,map_zero,neg_zero,neg_neg] using (congrArg Neg.neg (C.anti (C.D x))).symm
    rw [h,map_zero]

theorem traceFold_cycle (C : DifferentialBlock) (v : C.space) :
    C.traceFold.d v = 0 ↔ C.D v = 0 := by
  change C.sign (C.D v) = 0 ↔ _
  constructor
  · intro h
    rw [←C.invol (C.D v),h,map_zero]
  · intro h; rw [h,map_zero]

theorem traceFold_boundary (C : DifferentialBlock) (v : C.space) :
    (∃ x,C.traceFold.d x=v) ↔ ∃ x,C.D x=v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨-C.sign x,by change C.D (-C.sign x) = C.sign (C.D x); rw [map_neg,C.anti]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨-C.sign x,by
      change C.sign (C.D (-C.sign x))=C.D x
      rw [map_neg,← C.anti,C.invol]⟩

def cubeDualChain (as : List Axis) : Chain (monomialCube as).traceFold
    (monomialCube (as.map Axis.dual)).fold.dual where
  linear := cubeTrace as
  commutes x := by
    ext w
    change cubeTrace as x ((monomialCube (as.map Axis.dual)).D w) =
      cubeTrace as ((monomialCube as).sign ((monomialCube as).D x)) w
    rw [(monomialCube as).anti,map_neg,LinearMap.neg_apply]
    have h := cubeTrace_stokes as ((monomialCube as).sign x) w
    rw [(monomialCube as).invol] at h
    exact eq_neg_of_add_eq_zero_right h

private theorem section_test (E : DifferentialBlock) (hE : Contraction E) (l : Module.Dual ℂ E.space)
    (closed : ∀ x,l (E.D x)=0) (w : E.space) (hw : E.D w=0) :
    l w = hE.extract w * l (hE.sectionMap 1) := by
  have h := congrArg l (hE.decompose w)
  have hs : hE.sectionMap (hE.extract w) = hE.extract w • hE.sectionMap 1 := by
    rw [←map_smul,smul_eq_mul,mul_one]
  simp only [hw,hE.back_zero,add_zero,closed,map_sub,hs,map_smul,smul_eq_mul] at h
  exact sub_eq_zero.mp h.symm

theorem cubeDualChain_complete (as : List Axis) : (cubeDualChain as).complete := by
  let C := monomialCube as
  let E := monomialCube (as.map Axis.dual)
  let P := cubeTrace as
  let U := cubeContraction as
  let V := cubeContraction (as.map Axis.dual)
  apply complete_of_injective_surjective
  · intro x hx he
    apply (traceFold_boundary C x).mpr
    apply (cube_trace_radical as x ((traceFold_cycle C x).mp hx)).mp
    rintro y hy
    obtain ⟨l,hl⟩ := he
    have h := DFunLike.congr_fun hl y
    change P x y = l (E.D y) at h
    change E.D y=0 at hy
    rw [hy] at h
    exact h.trans ((show Module.Dual ℂ E.space from l).map_zero)
  · intro l hl
    change Module.Dual ℂ E.space at l
    have hclosed (v : E.space) : l (E.D v)=0 := DFunLike.congr_fun hl v
    let u := U.sectionMap 1
    let v := V.sectionMap 1
    let c := P u v
    let x := (l v/c) • u
    have hx : C.D x=0 := by change C.D (_ • U.sectionMap 1)=0; rw [map_smul,U.closed,smul_zero]
    have hP (w : E.space) : P x (E.D w)=0 := by
      have h := cubeTrace_stokes as (C.sign x) w
      rw [C.invol,show C.D (C.sign x)=0 by rw [← neg_eq_zero,← C.anti,hx,map_zero],
        map_zero,LinearMap.zero_apply,zero_add] at h
      exact h
    have ha : l-P x ∈ (LinearMap.ker E.D).dualAnnihilator := by
      apply ((LinearMap.ker E.D).mem_dualAnnihilator _).mpr
      intro w hw
      change l w-P x w=0
      rw [section_test E V l hclosed w hw,section_test E V (P x) hP w hw]
      by_cases hc : cohomological as
      · have hc' : c≠0 := harmonic_pair_nonzero as hc
        change V.extract w*l v - V.extract w*P ((l v/c) • u) v = 0
        rw [map_smul,LinearMap.smul_apply,smul_eq_mul]
        change _ - V.extract w*(l v/c*c)=0
        rw [div_mul_cancel₀ _ hc',sub_self]
      · have hd : ¬cohomological (as.map Axis.dual) := by
          intro h
          apply hc
          intro a ha
          have t := h a.dual (List.mem_map_of_mem ha)
          simpa only [Axis.dual_overlaps,Axis.dual_missing,or_comm] using t
        rw [inactive_extract _ hd w,zero_mul,zero_mul,sub_self]
    rw [←LinearMap.range_dualMap_eq_dualAnnihilator_ker] at ha
    obtain ⟨b,hb⟩ := ha
    refine ⟨x,b,(traceFold_cycle C x).mpr hx,?_⟩
    change P x+E.D.dualMap b=l
    rw [hb]
    abel

end Baxter.XYZ.Cech
