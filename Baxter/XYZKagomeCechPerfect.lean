/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechContraction
import Baxter.XYZKagomeCechTrace

/-! Perfect residue duality on the cohomology of the monomial product cover. -/
noncomputable section
namespace Baxter.XYZ.Cech

theorem Axis.dual_overlaps (a : Axis) : a.dual.overlaps ↔ a.missing := by
  simp only [Axis.overlaps,Axis.missing,Axis.dual]
  omega

theorem Axis.dual_missing (a : Axis) : a.dual.missing ↔ a.overlaps := by
  simp only [Axis.overlaps,Axis.missing,Axis.dual]
  omega

private theorem disjoint_choices (a : Axis) : a.overlaps → ¬ a.missing := by
  simp only [Axis.overlaps,Axis.missing]
  omega

def cohomological (as : List Axis) := ∀ a ∈ as, a.overlaps ∨ a.missing

theorem inactive_extract (as : List Axis) (h : ¬cohomological as) (v : (monomialCube as).space) :
    (cubeContraction as).extract v = 0 := by
  induction as with
  | nil => exact False.elim (h (by simp [cohomological]))
  | cons a as ih =>
    by_cases ht : cohomological as
    · have hq : ¬ (a.overlaps ∨ a.missing) := fun ha => h (by simpa [cohomological] using And.intro ha ht)
      change (cubeContraction as).extract (projectBlock a _ v)=0
      simp [projectBlock,LinearMap.coe_mk,AddHom.coe_mk,not_or.mp hq]
    · exact ih ht _

def harmonicParity : List Axis → ℂ
  | [] => 1
  | a :: as => if a.missing then -harmonicParity as else harmonicParity as

private theorem harmonicParity_ne (as : List Axis) : harmonicParity as ≠ 0 := by
  induction as with
  | nil => simp [harmonicParity]
  | cons a as ih => by_cases hm : a.missing <;> simp [harmonicParity,hm,ih]

private theorem section_parity (as : List Axis) (t : ℂ) :
    (monomialCube as).sign ((cubeContraction as).sectionMap t) =
      harmonicParity as • (cubeContraction as).sectionMap t := by
  induction as with
  | nil => change t=(1:ℂ) • t; rw [one_smul]
  | cons a as ih =>
    apply Subtype.ext
    change (blockSign a _ (sectionBlock a _ ((cubeContraction as).sectionMap t))).val =
      harmonicParity (a::as) • (sectionBlock a _ ((cubeContraction as).sectionMap t)).val
    by_cases ho : a.overlaps
    · have hn := disjoint_choices a ho
      simp [blockSign,sectionBlock,LinearMap.coe_mk,AddHom.coe_mk,ho,hn,harmonicParity,ih]
    · by_cases hn : a.missing <;>
        simp [blockSign,sectionBlock,LinearMap.coe_mk,AddHom.coe_mk,ho,hn,harmonicParity,ih]

theorem harmonic_pair_nonzero (as : List Axis) (h : cohomological as) :
    cubeTrace as ((cubeContraction as).sectionMap 1)
      ((cubeContraction (as.map Axis.dual)).sectionMap 1) ≠ 0 := by
  induction as with
  | nil => change (1:ℂ)*1≠0; norm_num
  | cons a as ih =>
    obtain ⟨ha,ht⟩ : (a.overlaps ∨ a.missing) ∧ cohomological as := by
      simpa [cohomological] using h
    let v := (cubeContraction as).sectionMap 1
    let w := (cubeContraction (as.map Axis.dual)).sectionMap 1
    change cubeTrace as ((monomialCube as).sign (sectionBlock a _ v).val.1) (sectionBlock a.dual _ w).val.2.2 +
      cubeTrace as (sectionBlock a _ v).val.2.2 (sectionBlock a.dual _ w).val.2.1 ≠ 0
    rcases ha with ha | ha
    · have hn := disjoint_choices a ha
      simpa [v,w,sectionBlock,LinearMap.coe_mk,AddHom.coe_mk,ha,hn,Axis.dual_overlaps,Axis.dual_missing,
        section_parity,harmonicParity_ne] using ih ht
    · have hn : ¬a.overlaps := fun h => disjoint_choices a h ha
      simpa [v,w,sectionBlock,LinearMap.coe_mk,AddHom.coe_mk,ha,hn,Axis.dual_overlaps,Axis.dual_missing] using ih ht

/-- The radical of the chain-level residue pairing on closed Laurent
cochains consists exactly of Čech boundaries. -/
theorem cube_trace_radical (as : List Axis) (v : (monomialCube as).space)
    (hv : (monomialCube as).D v=0) :
    (∀ w, (monomialCube (as.map Axis.dual)).D w=0 → cubeTrace as v w=0) ↔
      ∃ u, (monomialCube as).D u=v := by
  constructor
  · intro h
    apply (cube_exact_iff as v hv).mpr
    by_cases hc : cohomological as
    · let C := cubeContraction as
      let E := cubeContraction (as.map Axis.dual)
      let w := E.sectionMap 1
      have hw : (monomialCube (as.map Axis.dual)).D w=0 := E.closed 1
      have H := cubeTrace_stokes as (C.back v) w
      have he : (monomialCube as).D (C.back v) = v-C.sectionMap (C.extract v) := by
        simpa [hv,C.back_zero] using C.decompose v
      have hs : C.sectionMap (C.extract v) = (C.extract v) • C.sectionMap 1 := by
        rw [← map_smul,smul_eq_mul,mul_one]
      rw [he,hs] at H
      simp only [hw,map_zero,add_zero,map_sub,LinearMap.sub_apply,h w hw,map_smul,LinearMap.smul_apply,
        smul_eq_mul,zero_sub,neg_eq_zero] at H
      exact (mul_eq_zero.mp H).resolve_right (harmonic_pair_nonzero as hc)
    · exact inactive_extract as hc v
  · rintro ⟨u,rfl⟩ w hw
    simpa [hw] using cubeTrace_stokes as u w

end Baxter.XYZ.Cech
