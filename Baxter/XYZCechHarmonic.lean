/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZCechChartGrade
import Baxter.XYZKagomeCechContraction

/-! Homogeneous contractions of the cubical Čech complex. -/
noncomputable section
namespace Baxter.XYZ.Cech

/-- A Laurent block contributes one cohomology coefficient when every
axis is globally regular or a residue. The residue axes determine its degree. -/
def harmonicAt : List Axis → ℤ → Prop
  | [], q => q = 0
  | a :: as, q => (a.overlaps ∧ harmonicAt as q) ∨ (a.missing ∧ harmonicAt as (q-1))

/-- The explicit cubical primitive lowers Čech degree by one. -/
theorem cubeBack_grade (as : List Axis) (q : ℤ) (v : (monomialCube as).space)
    (hv : v ∈ cubeGrade as q) :
    (cubeContraction as).back v ∈ cubeGrade as (q-1) := by
  induction as generalizing q with
  | nil => exact Submodule.zero_mem _
  | cons a as ih =>
    obtain ⟨hl,hr,ho⟩ := hv
    let h := cubeContraction as
    let t : (monomialCube as).space × (monomialCube as).space × (monomialCube as).space :=
      if 0 ≤ a.exponent then
        if a.exponent ≤ a.twist then (h.back v.val.1, h.back v.val.1 + v.val.2.2, 0)
        else (-v.val.2.2,0,0)
      else if a.exponent ≤ a.twist then (0,v.val.2.2,0)
      else (0,0,-h.back v.val.2.2)
    change t.1 ∈ cubeGrade as (q-1) ∧ t.2.1 ∈ cubeGrade as (q-1) ∧ t.2.2 ∈ cubeGrade as (q-1-1)
    have hb := ih q _ hl
    have hbo := ih (q-1) _ ho
    by_cases l : 0 ≤ a.exponent <;> by_cases r : a.exponent ≤ a.twist
    · simpa only [t,h,if_pos l,if_pos r] using
        And.intro hb (And.intro ((cubeGrade as (q-1)).add_mem hb ho) (cubeGrade as (q-1-1)).zero_mem)
    · simpa only [t,if_pos l,if_neg r] using
        And.intro ((cubeGrade as (q-1)).neg_mem ho)
          (And.intro (cubeGrade as (q-1)).zero_mem (cubeGrade as (q-1-1)).zero_mem)
    · simpa only [t,if_neg l,if_pos r] using
        And.intro (cubeGrade as (q-1)).zero_mem (And.intro ho (cubeGrade as (q-1-1)).zero_mem)
    · simpa only [t,h,if_neg l,if_neg r] using
        And.intro (cubeGrade as (q-1)).zero_mem
          (And.intro (cubeGrade as (q-1)).zero_mem ((cubeGrade as (q-1-1)).neg_mem hbo))

/-- Off the harmonic boxes every homogeneous cocycle has zero Laurent coefficient. -/
theorem cubeExtract_eq_zero (as : List Axis) (q : ℤ) (v : (monomialCube as).space)
    (hv : v ∈ cubeGrade as q) (hh : ¬harmonicAt as q) :
    (cubeContraction as).extract v = 0 := by
  induction as generalizing q with
  | nil =>
    have he : v = (0 : (monomialCube []).space) := by simpa [cubeGrade,show q ≠ 0 from hh] using hv
    rw [he,map_zero]
  | cons a as ih =>
    obtain ⟨hl,hr,ho⟩ := hv
    change (cubeContraction as).extract (projectBlock a _ v) = 0
    by_cases l : a.overlaps
    · simpa [projectBlock,l] using ih q v.val.1 hl (fun H => hh (Or.inl ⟨l,H⟩))
    · by_cases m : a.missing
      · simpa [projectBlock,l,m] using ih (q-1) v.val.2.2 ho (fun H => hh (Or.inr ⟨m,H⟩))
      · simp [projectBlock,l,m]

/-- Graded ordinary cohomology vanishes off the indicated Čech exponent box. -/
theorem cube_boundary_off_harmonic (as : List Axis) (q : ℤ) (v : (monomialCube as).space)
    (hv : v ∈ cubeGrade as q) (hz : (monomialCube as).D v = 0) (hh : ¬harmonicAt as q) :
    ∃ b ∈ cubeGrade as (q-1), (monomialCube as).D b = v := by
  refine ⟨(cubeContraction as).back v, cubeBack_grade as q v hv, ?_⟩
  simpa [hz,cubeExtract_eq_zero as q v hv hh,(cubeContraction as).back_zero] using
    (cubeContraction as).decompose v

/-- The canonical nonzero box representative is homogeneous of the
specified degree. Extracting it recovers its Laurent coefficient. -/
theorem harmonic_section (as : List Axis) (q : ℤ) (h : harmonicAt as q) (c : ℂ) :
    (cubeContraction as).sectionMap c ∈ cubeGrade as q ∧
    (cubeContraction as).extract ((cubeContraction as).sectionMap c) = c := by
  induction as generalizing q with
  | nil =>
    obtain rfl : q = 0 := h
    exact ⟨by simp [cubeGrade],rfl⟩
  | cons a as ih =>
    let t := (cubeContraction as).sectionMap c
    let v : (monomialCube as).space × (monomialCube as).space × (monomialCube as).space :=
      if a.overlaps then (t,t,0) else if a.missing then (0,0,t) else 0
    change (v.1 ∈ cubeGrade as q ∧ v.2.1 ∈ cubeGrade as q ∧ v.2.2 ∈ cubeGrade as (q-1)) ∧
      (cubeContraction as).extract (if a.overlaps then v.1 else if a.missing then v.2.2 else 0) = c
    rcases h with ⟨ho,ht⟩ | ⟨hm,ht⟩
    · obtain ⟨hg,he⟩ := ih q ht
      simpa only [v,if_pos ho] using And.intro (And.intro hg (And.intro hg (cubeGrade as (q-1)).zero_mem)) he
    · obtain ⟨hg,he⟩ := ih (q-1) ht
      have ho : ¬a.overlaps := fun ha => (not_le.mpr hm.1) ha.1
      simpa only [v,if_neg ho,if_pos hm] using
        And.intro (And.intro (cubeGrade as q).zero_mem (And.intro (cubeGrade as q).zero_mem hg)) he

/-- Multiplication on a pair of harmonic Laurent boxes that use the same
chart degree on every spin. This applies to all-gap rows and also to the
exceptional mixed row when the multiplied face avoids the regular spins. -/
theorem translateCube_harmonic (ss : List AxisShift)
    (compatible : ∀ s ∈ ss, (s.source.overlaps ∧ s.dest.overlaps) ∨
      (s.source.missing ∧ s.dest.missing))
    (v : (monomialCube (ss.map AxisShift.source)).space) :
    (cubeContraction (ss.map AxisShift.dest)).extract (translateCube ss v) =
      (cubeContraction (ss.map AxisShift.source)).extract v := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have ht (a) (ha : a ∈ ss) := compatible a (List.mem_cons_of_mem _ ha)
    rcases compatible s (List.mem_cons_self ..) with ⟨hS,hD⟩ | ⟨hS,hD⟩
    · change (cubeContraction _).extract (projectBlock s.dest _ (translateCube (s::ss) v)) =
        (cubeContraction _).extract (projectBlock s.source _ v)
      simp only [projectBlock,LinearMap.coe_mk,AddHom.coe_mk,if_pos hS,if_pos hD]
      exact ih ht v.val.1
    · have hnS : ¬s.source.overlaps := fun ho => (not_le.mpr hS.1) ho.1
      have hnD : ¬s.dest.overlaps := fun ho => (not_le.mpr hD.1) ho.1
      change (cubeContraction _).extract (projectBlock s.dest _ (translateCube (s::ss) v)) =
        (cubeContraction _).extract (projectBlock s.source _ v)
      simp only [projectBlock,LinearMap.coe_mk,AddHom.coe_mk,if_neg hnS,if_neg hnD,if_pos hS,if_pos hD]
      exact ih ht v.val.2.2

end Baxter.XYZ.Cech
