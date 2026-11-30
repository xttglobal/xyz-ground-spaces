/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Baxter.XYZKagomeCechCells
import Baxter.XYZCechSpinGrading

/-! The full cubical differential and its grading, in the independent
affine intersection coordinates used for the two-open refinement. -/
noncomputable section
namespace Baxter.XYZ.Cech

abbrev SpinCell := List (Option Bool)

def cellBoundary {T : Type*} [AddCommGroup T] : (SpinCell → T) → SpinCell → T
  | _,[] => 0
  | f,some b :: c => cellBoundary (fun u => f (some b::u)) c
  | f,none :: c => f (some true::c)-f (some false::c)-cellBoundary (fun u => f (none::u)) c

theorem cube_cell_d (as : List Axis) (v : (monomialCube as).space) (c : SpinCell) (hc : c.length=as.length) :
    chartCoefficient as c ((monomialCube as).D v)=cellBoundary (fun u => chartCoefficient as u v) c := by
  induction as generalizing c with
  | nil =>
    have h : c=[] := List.length_eq_zero_iff.mp hc
    subst c
    rfl
  | cons a as ih =>
    cases c with
    | nil => simp at hc
    | cons b c =>
      have hl := Nat.succ.inj hc
      cases b with
      | some b => cases b <;> exact ih _ c hl
      | none =>
        change chartCoefficient as c (v.val.2.1-v.val.1-(monomialCube as).D v.val.2.2)=_
        rw [map_sub,map_sub,ih _ c hl]
        rfl

theorem sample_cell_d {n : ℕ} (d : LaurentIndex n) (v : (laurentColumn d).space) (c : SpinCell) (hc : c.length=n) :
    sample d c ((laurentColumn d).D v)=cellBoundary (fun u => sample d u v) c := by
  have ev (f : SpinCell → Laurent (Fin n)) (u : SpinCell) (k : LaurentIndex n) :
      (cellBoundary f u) k=cellBoundary (fun c => f c k) u := by
    induction u generalizing f with
    | nil => rfl
    | cons b c ih =>
      cases b with
      | some b => exact ih _
      | none => change _-_-((cellBoundary (fun u => f (none::u)) c) k)=_-_-_; rw [ih]
  ext k
  rw [ev]
  exact cube_cell_d (axesAt d k) (v k) c (by simpa [axesAt] using hc)

theorem cell_cochains_graded {n : ℕ} (d : LaurentIndex n) (q : ℤ) (v : (laurentColumn d).space) :
    v∈laurentGrade d q ↔ ∀ c : SpinCell,c.length=n → (cellDegree c:ℤ)≠q → sample d c v=0 := by
  constructor
  · intro h c hc hq
    ext k
    exact (cubeGrade_iff_chart _ _ _).mp (h k) c (by simpa [axesAt] using hc) hq
  · intro h k
    apply (cubeGrade_iff_chart _ _ _).mpr
    intro c hc hq
    exact DFunLike.congr_fun (h c (by simpa [axesAt] using hc) hq) k

end Baxter.XYZ.Cech
