/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechGrading
import Baxter.XYZKagomeCechTrace

noncomputable section
namespace Baxter.XYZ.Cech

/-- Membership in a grade is read at chart coefficient cells. Each overlap
counts once. This criterion is invariant under every homogeneous chart shift. -/
def cellDegree (cell : List (Option Bool)) : ℤ := (cell.count none : ℕ)

theorem cubeGrade_iff_chart (as : List Axis) (v : (monomialCube as).space) (q : ℤ) :
    v ∈ cubeGrade as q ↔ ∀ cell : List (Option Bool), cell.length = as.length →
      cellDegree cell ≠ q → chartCoefficient as cell v = 0 := by
  induction as generalizing q with
  | nil =>
    by_cases h : q = 0
    · subst q
      simp [cubeGrade,cellDegree]
    · simp [cubeGrade,h,cellDegree,Ne.symm h,chartCoefficient]
      rfl
  | cons a as ih =>
    change (_ ∈ cubeGrade as q ∧ _ ∈ cubeGrade as q ∧ _ ∈ cubeGrade as (q-1)) ↔ _
    constructor
    · rintro ⟨ha,hb,hc⟩ cell hlen hq
      cases cell with
      | nil => simp at hlen
      | cons c cell =>
        have hl : cell.length = as.length := by simpa using hlen
        cases c with
        | none =>
          apply (ih v.val.2.2 (q-1)).mp hc cell hl
          simp [cellDegree] at hq ⊢
          omega
        | some b =>
          cases b
          · exact (ih v.val.1 q).mp ha cell hl (by simpa [cellDegree] using hq)
          · exact (ih v.val.2.1 q).mp hb cell hl (by simpa [cellDegree] using hq)
    · intro h
      refine ⟨(ih _ _).mpr ?_,(ih _ _).mpr ?_,(ih _ _).mpr ?_⟩
      · intro cs hl hq
        exact h (some false::cs) (by simp [hl]) (by simpa [cellDegree] using hq)
      · intro cs hl hq
        exact h (some true::cs) (by simp [hl]) (by simpa [cellDegree] using hq)
      · intro cs hl hq
        apply h (none::cs) (by simp [hl])
        simp [cellDegree] at hq ⊢
        omega

theorem translateCube_grade (ss : List AxisShift) (q : ℤ)
    (v : (monomialCube (ss.map AxisShift.source)).space)
    (hg : v ∈ cubeGrade _ q) : translateCube ss v ∈ cubeGrade _ q := by
  induction ss generalizing q with
  | nil => exact hg
  | cons s ss ih =>
    obtain ⟨ha,hb,hc⟩ := hg
    exact ⟨ih q v.val.1 ha, ih q v.val.2.1 hb, ih (q-1) v.val.2.2 hc⟩

end Baxter.XYZ.Cech
